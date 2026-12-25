#!/usr/bin/env cabal
{- cabal:
build-depends: base, array, containers, bytestring
-}

import qualified Data.Array as A
import qualified Data.Map.Strict as M
import qualified Data.IntMap.Strict as IM
import qualified Data.Set as S
import qualified Data.ByteString.Char8 as BS
import GHC.OldList (zipWith7)

type Pos = (Int, Int)
type NodeId = Pos
type Slot = Pos
type Cost = Int
type Depth = Int
type RoomId = Char
type Grid a = A.Array Pos a

data Side = North | South | West | East
  deriving (Show, Eq, Ord)

type Ports = M.Map Side (IM.IntMap NodeId)
type Graph = M.Map NodeId [(NodeId, Cost)]

data Summary = Summary
  { sideLen :: Int
  , ports   :: Ports
  , graph   :: Graph
  } deriving (Show)

data Room = Room
  { layout   :: Grid RoomId
  , concrete :: Grid Char
  }

type Rooms = M.Map RoomId Room
type Children = M.Map Slot Summary
type Cache = M.Map (Depth, RoomId) Summary

-- 1. 一番具体的な盤面からグラフを作る
-- | 通路の隣接グラフを作る
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["#####","#####",".....","#####","#####"])
-- >>> M.keys (baseGraph g)
-- [(2,0),(2,1),(2,2),(2,3),(2,4)]
-- >>> M.lookup (2,0) (baseGraph g)
-- Just [((2,1),1)]
-- >>> S.fromList <$> M.lookup (2,2) (baseGraph g)
-- Just (fromList [((2,1),1),((2,3),1)])
-- >>> M.lookup (0,0) (baseGraph g)
-- Nothing
baseGraph :: Grid Char -> Graph
baseGraph grid = M.fromList
  [ (p, [(q, 1) | q <- [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]
                , S.member q s])
  | p@(x, y) <- aisles
  ]
  where
    aisles = [p | (p, c) <- A.assocs grid, c == '.']
    s = S.fromList aisles

-- | 外周の通路を辺ごとに管理する
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> M.lookup North (basePorts g) >>= IM.lookup 2
-- Just (0,2)
-- >>> M.lookup South (basePorts g) >>= IM.lookup 2
-- Just (4,2)
-- >>> M.lookup West (basePorts g) >>= IM.lookup 2
-- Just (2,0)
-- >>> M.lookup East (basePorts g) >>= IM.lookup 2
-- Just (2,4)
-- >>> M.lookup West (basePorts g) >>= IM.lookup 1
-- Nothing
basePorts :: Grid Char -> Ports
basePorts grid = M.fromList
  [ (North, makePorts (\i -> (0,i)))
  , (South, makePorts (\i -> (n,i)))
  , (West,  makePorts (\i -> (i,0)))
  , (East,  makePorts (\i -> (i,n)))
  ]
  where
    (_, (n, _)) = A.bounds grid
    makePorts toPos = IM.fromList
      [ (i, p)
      | i <- [0..n]
      , let p = toPos i
      , grid A.! p == '.'
      ]

-- | 具体マップの Summary を作る
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> let s = baseSummary g
-- >>> sideLen s
-- 5
-- >>> M.lookup West (ports s) >>= IM.lookup 2
-- Just (2,0)
-- >>> M.keys (graph s)
-- [(0,2),(2,0),(2,4),(4,2)]
-- >>> M.lookup (2,0) (graph s) >>= lookup (2,4)
-- Just 6
baseSummary :: Grid Char -> Summary
baseSummary grid = pruneSummary $ Summary sideLen ports graph
  where
    ((a, _), (b, _)) = A.bounds grid
    sideLen = b - a + 1
    ports = basePorts grid
    graph = compressGraph (baseGraph grid) ports


-- 2. 子マップの座標を親マップの座標に変換する
-- | 子マップ内の座標を親マップ内の座標へ変換する
-- >>> toParent 5 (0,0) (2,4)
-- (2,4)
-- >>> toParent 5 (0,1) (2,0)
-- (2,5)
-- >>> toParent 5 (2,3) (1,4)
-- (11,19)
toParent :: Int -> Slot -> NodeId -> NodeId
toParent childLen (a, b) (x, y) = (x + a * childLen, y + b * childLen)

-- 3. 子マップをつなげ、親のグラフを作る
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> let cs = M.fromList [((0,0), baseSummary g), ((0,1), baseSummary g)]
-- >>> M.lookup (2,5) (childGraph cs) >>= lookup (2,9)
-- Just 6
-- >>> M.lookup (2,4) (childGraph cs) >>= lookup (2,5)
-- Nothing
childGraph :: Children -> Graph
childGraph children = M.fromList
  [ (liftNode p, liftEdges edges)
  | (slot, summary) <- M.assocs children
  , let liftNode = toParent (sideLen summary) slot
        liftEdges = map (\(nodeId, cost) -> (liftNode nodeId, cost))
  , (p, edges) <- M.assocs (graph summary)
  ]

-- | 隣接する子マップのポートを接続する
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> let s = baseSummary g
-- >>> let cs = M.fromList [((0,0),s), ((0,1),s), ((1,0),s)]
-- >>> let sg = seamGraph cs
-- >>> M.lookup (2,4) sg >>= lookup (2,5)
-- Just 1
-- >>> M.lookup (2,5) sg >>= lookup (2,4)
-- Just 1
-- >>> M.lookup (4,2) sg >>= lookup (5,2)
-- Just 1
-- >>> M.lookup (5,2) sg >>= lookup (4,2)
-- Just 1
-- >>> M.null (seamGraph (M.singleton (0,0) s))
-- True
-- >>> let h = A.listArray ((0,0),(4,4)) (concat ["#####",".....","#####","#####","#####"])
-- >>> M.null (seamGraph (M.fromList [((0,0),s), ((0,1),baseSummary h)]))
-- True
seamGraph :: Children -> Graph
seamGraph children = M.fromListWith (++) $ concat
  [ connect sideA sideB slot s neighbor t
  | (slot@(r,c), s) <- M.assocs children
  , (neighbor, sideA, sideB) <- [((r,c+1), East, West), ((r+1,c), South, North)]
  , Just t <- [M.lookup neighbor children]
  ]
  where
    connect :: Side -> Side
            -> Slot -> Summary
            -> Slot -> Summary
            -> [(NodeId, [(NodeId, Cost)])]
    connect sideA sideB slotA a slotB b =
        [ d
        | (pa', pb') <- IM.elems (IM.intersectionWith (,) pa pb)
        , let p = toParent (sideLen a) slotA pa'
              q = toParent (sideLen b) slotB pb'
        , d <- [(p, [(q, 1)]), (q, [(p, 1)])]
        ]
      where
        pa = M.findWithDefault IM.empty sideA (ports a)
        pb = M.findWithDefault IM.empty sideB (ports b)

outerPorts :: Children -> Ports
outerPorts children = M.fromList [ (North, north) , (South, south) , (West,  west) , (East,  east) ]
  where
    lastRow = maximum (map fst (M.keys children))
    lastCol = maximum (map snd (M.keys children))

    makeSide :: Side -> (Slot -> Bool) -> (Slot -> Int) -> IM.IntMap NodeId
    makeSide side isOuterSlot slotOffset = IM.fromList
            [ (k + (slotOffset slot) * l, liftNode v)
            | (slot@(x, y), s) <- M.assocs children
            , isOuterSlot slot
            , let l = sideLen s
                  m = M.findWithDefault (IM.empty) side (ports s)
                  liftNode = toParent l slot
            , (k, v) <- IM.assocs m
            ]

    north = makeSide North ((== 0) . fst) snd
    south = makeSide South ((== lastRow) . fst) snd
    west = makeSide West ((== 0) . snd) fst
    east = makeSide East ((== lastCol) . snd) fst

buildParent :: Children -> Summary
buildParent children = Summary parentLen outer compressed
  where
    childLen = sideLen (snd (M.findMin children))
    parentLen = childLen * 19
    g = M.unionWith (++) (childGraph children) (seamGraph children)
    outer = outerPorts children
    compressed = compressGraph g outer

-- 4. 最短路を計算し、外周ポートだけに圧縮する
-- | 始点群から各頂点への最短距離
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> M.lookup (2,4) (dijkstra (baseGraph g) [(2,0)])
-- Just 6
-- >>> M.lookup (2,0) (dijkstra (baseGraph g) [(2,0)])
-- Just 0
dijkstra :: Graph -> [NodeId] -> M.Map NodeId Cost
dijkstra graph startNodes = go (M.empty) (S.fromList [(0, p) | p <- startNodes])
  where
    go :: M.Map NodeId Cost -> S.Set (Cost, Pos) -> M.Map NodeId Cost
    go seen queue = case S.minView queue of
      Nothing -> seen
      Just ((c, nodeId), rest)
        | M.member nodeId seen -> go seen rest
        | otherwise -> let seen' = M.insert nodeId c seen
                           candidate = filter (\(nodeId', _) -> M.notMember nodeId' seen') (M.findWithDefault [] nodeId graph)
                           addition = map (\(nodeId', c') -> (c+c', nodeId')) candidate
                       in go seen' (S.union rest (S.fromList addition))


-- | 外周ポート間の最短距離だけを残す
-- >>> let g = A.listArray ((0,0),(4,4)) (concat ["##.##","##..#","..#..","#...#","##.##"])
-- >>> let compressed = compressGraph (baseGraph g) (basePorts g)
-- >>> M.keys compressed
-- [(0,2),(2,0),(2,4),(4,2)]
-- >>> M.lookup (2,0) compressed >>= lookup (2,4)
-- Just 6
-- >>> M.lookup (2,0) compressed >>= lookup (4,2)
-- Just 4
-- >>> M.lookup (2,4) compressed >>= lookup (2,0)
-- Just 6
-- >>> let g2 = A.listArray ((0,0),(4,4)) (concat ["##.##","#####",".....","#####","##.##"])
-- >>> let compressed2 = compressGraph (baseGraph g2) (basePorts g2)
-- >>> M.lookup (2,0) compressed2 >>= lookup (0,2)
-- Nothing
compressGraph :: Graph -> Ports -> Graph
compressGraph graph ports = M.fromList
  [(p, edgesFrom p) | p <- S.toList portNodes]
  where
    portNodes :: S.Set NodeId
    portNodes = S.fromList (concatMap (IM.elems) (M.elems ports))

    edgesFrom :: NodeId -> [(NodeId, Cost)]
    edgesFrom p = filter ((\n -> S.member n portNodes) . fst) (M.assocs distances)
      where
        distances = dijkstra graph [p]

-- 5. 再帰的に子マップを解いてキャッシュする
buildSummary :: Rooms -> Depth -> RoomId -> Cache
             -> (Summary, Cache)
buildSummary rooms depth roomId cache =
  case M.lookup (depth, roomId) cache of
    Just res -> (res, cache)
    Nothing
      | depth == 0 -> let room = rooms M.! roomId
                          s = pruneSummary $ baseSummary (concrete room)
                          cache' = M.insert (depth, roomId) s cache
                      in (s, cache')
      | otherwise -> let room = rooms M.! roomId
                         ls = A.assocs (layout room)
                         (children, cache') = foldl' step (M.empty, cache) ls
                         s = pruneSummary $ buildParent children

                         step :: (Children, Cache) -> (Slot, RoomId) -> (Children, Cache)
                         step (current, cache) (slot, roomId) = let (s, cache') = buildSummary rooms (depth - 1) roomId cache
                                                                    next = M.insert slot s current
                                                                in (next, cache')
                     in (s, M.insert (depth, roomId) s cache')

-- 6. 最上位の西から東への最短路
solve :: Summary -> Int
solve s = minimum [c | (nodeId, c) <- M.assocs res, S.member nodeId goals ]
  where
    p = ports s
    starts = IM.elems (p M.! West)
    goals = S.fromList (IM.elems (p M.! East))
    res = dijkstra (graph s) starts


-- input をパース
parseRooms :: [String] -> Rooms
parseRooms = M.fromList . go
  where
    go rows = case dropWhile null rows of
      [] -> []
      header : rest ->
        let ["Room", ['"', rid, '"', ':']] = words header
            (ls, rest') = splitAt 19 (dropWhile null rest)
            (cs, rest'') = splitAt 19 (dropWhile null rest')
        in (rid, Room (parseGrid ls) (parseGrid cs))
             : go rest''

    parseGrid :: [String] -> Grid Char
    parseGrid rows =
        A.listArray ((0,0), (length rows - 1, length (head rows) - 1))
          (concat rows)

-- 接続しても無駄な Port を整理
pruneSummary :: Summary -> Summary
pruneSummary (Summary s p g) = Summary s p' g'
  where
    g' = M.filterWithKey keep g
    valid = M.keysSet g'
    p' = M.map (IM.filter (`S.member` valid)) p

    keep node@(x, y) edges = connected || corner
      where
        connected = any (\(q, _) -> q /= node) edges
        corner = (x == 0 || x == s - 1) && (y == 0 || y == s - 1)

main :: IO ()
main = do
  ls <- map BS.unpack . BS.lines <$> BS.getContents

  let rooms = parseRooms ls
      (s, cache) = buildSummary rooms 9 'T' M.empty
      c = solve s
  print c
