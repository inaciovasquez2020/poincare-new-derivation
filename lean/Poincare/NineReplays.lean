import Std

/- Exact finite checks for the nine prefixes from repository commit
   561e5091e3a2026379304f8c3bccc69beb43563c, U16 and cyclic20.
   Vertex i is encoded by bit i. Input transcription and the PL
   interpretation are external. The new cone vertex has index n. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Poincare.Replay16

def facets : List Nat := [83,166,209,269,332,418,531,538,657,664,771,773,836,1062,1076,1283,1314,1328,1542,1546,1672,2124,2152,2433,2566,2628,2656,3084,3092,3329,3344,4109,4137,4248,4304,4866,5132,5256,5312,6168,6184,6658,6688,8218,8274,8496,8608,8709,9732,10264,10512,10624,12293,12321,12336,12368,13316,13376,16436,16451,16548,16577,16992,17216,17411,17418,18561,19457,19464,20528,21024,21248,24586,24642,24672,24736,26632,26752,32809,32872,32902,33033,33096,33153,33154,33409,33984,34432,34822,34836,37122,38914,38928,40993,41056,41473,42048,42496,49172,49284,49344,49472,53264,53504]

def bits (x : Nat) : List Nat :=
  ((List.range 17).map (fun i => 2^i)).filter (fun j => x &&& j != 0)

def side (a b : Nat) : List Nat := (bits b).map (fun j => a + (b-j))

def replay (ts : List Nat) : List (Nat × Nat) → Bool
  | [] => ts.length == 104 && ts.foldl (fun s t => s ||| t) 0 == 131071
  | (a,b)::ms =>
    let old := side a b
    let hit := ts.filter (fun t => t &&& a == a)
    a != 0 && b != 0 && a + b < 131072 && (a &&& b) == 0 &&
    (bits (a+b)).length == 5 &&
    !(ts.any (fun t => t &&& b == b)) &&
    hit.length == old.length && old.all (fun t => hit.contains t) &&
    replay (side b a ++ ts.filter (fun t => t &&& a != a)) ms

/-- Intersection with earlier facets consists exactly of the specified
    boundary triangles and their subfaces. Each occurs once. -/
def shell (prior : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a,b)::ms =>
    let r := b - 65536
    let t := a + r
    b >= 65536 && facets.contains t &&
    (if prior.isEmpty then r == 0 else r != 0 && (bits r).length <= 3) &&
    !(prior.any (fun s => s &&& r == r)) &&
    (side a r).all (fun f => (prior.filter (fun s => s &&& f == f)).length == 1) &&
    shell (t :: prior) ms

def levels (ts : List Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::ms =>
    let next := side b a ++ ts.filter (fun t => t &&& a != a)
    let v := (bits (next.foldl (fun s t => s ||| t) 0)).length
    (4 * (next.length - v)) :: levels next ms

theorem input_check : facets.length = 104 ∧ facets.Pairwise (· ≠ ·) ∧
    facets.all (fun t => t < 65536 && (bits t).length == 4) = true ∧
    facets.foldl (fun s t => s ||| t) 0 = 65535 := by decide +kernel
#print axioms input_check

def m4 : List (Nat × Nat) := [(531,65536),(19,65600),(81,65664),(17,66176),(656,65544),(528,65546),(522,66560),(520,66688),(1160,69632),(136,69648),(144,69696),(4224,66624),(5184,73728),(4160,73744),(80,73730),(18,73736)]
theorem orbit_4 :
    m4.length = 16 ∧ shell [] m4 = true ∧ replay facets m4 = true ∧
    levels facets m4 = [360,364,368,364,368,364,368,364,368,364,360,356,360,356,352,348] := by decide +kernel
#print axioms orbit_4

def m5 : List (Nat × Nat) := [(40993,65536),(8225,69632),(4129,65544),(33,98312),(4105,65540),(4097,73732),(32777,65792),(9,65796),(33032,65600),(264,65604),(324,66048),(260,66049),(32776,65632),(5,74240),(8193,98816),(32800,73792)]
theorem orbit_5 :
    m5.length = 16 ∧ shell [] m5 = true ∧ replay facets m5 = true ∧
    levels facets m5 = [360,364,368,364,368,364,368,364,368,364,368,364,360,356,352,348] := by decide +kernel
#print axioms orbit_5

def m6 : List (Nat × Nat) := [(83,65536),(81,65664),(193,81920),(65,81922),(16450,73728),(66,73744),(24578,65544),(8194,65560),(16387,66560),(16386,66568),(1034,66048),(10,66064),(18,66049),(17,66176),(528,65672),(520,66688)]
theorem orbit_6 :
    m6.length = 16 ∧ shell [] m6 = true ∧ replay facets m6 = true ∧
    levels facets m6 = [360,364,368,364,368,364,368,364,368,364,368,364,360,356,352,348] := by decide +kernel
#print axioms orbit_6
end Poincare.Replay16

namespace Poincare.Replay20

def facets : List Nat := [15,30,60,120,141,240,282,480,523,564,649,960,1046,1128,1298,1539,1920,2092,2129,2256,2596,3075,3078,3840,4131,4184,4258,4512,5192,6147,6150,6156,7680,8262,8368,8453,8516,8961,9024,10384,12294,12300,12312,15360,16524,16736,16906,17032,17922,18048,20513,20768,22529,24588,24600,24624,30720,33048,33409,33472,33812,34064,35844,36096,41026,41473,41536,45058,49176,49200,49248,61440,65669,66096,66818,66944,67624,68128,71688,72192,73733,82052,82946,83072,90116,98352,98400,98433,98496,106497,122880,131153,131338,132192,133636,133888,135248,136256,143376,144384,147466,164104,165892,166144,180232,196704,196800,196866,196992,212994,245760,262179,262306,262676,264257,264384,267272,267776,270496,272512,278561,280577,286752,288768,294932,328208,331784,332288,360464,393281,393408,393600,393732,393984,425988,491520,524295,524358,524549,524612,525057,525352,525825,526353,527361,528514,528768,534544,535552,540992,545024,557122,561154,573504,577536,589864,655377,656416,663568,664576,720928,786435,786562,786816,787200,787464,787968,851976,917505,983040]

def bits (x : Nat) : List Nat :=
  ((List.range 21).map (fun i => 2^i)).filter (fun j => x &&& j != 0)

def side (a b : Nat) : List Nat := (bits b).map (fun j => a + (b-j))

def replay (ts : List Nat) : List (Nat × Nat) → Bool
  | [] => ts.length == 170 && ts.foldl (fun s t => s ||| t) 0 == 2097151
  | (a,b)::ms =>
    let old := side a b
    let hit := ts.filter (fun t => t &&& a == a)
    a != 0 && b != 0 && a + b < 2097152 && (a &&& b) == 0 &&
    (bits (a+b)).length == 5 &&
    !(ts.any (fun t => t &&& b == b)) &&
    hit.length == old.length && old.all (fun t => hit.contains t) &&
    replay (side b a ++ ts.filter (fun t => t &&& a != a)) ms

/-- Intersection with earlier facets consists exactly of the specified
    boundary triangles and their subfaces. Each occurs once. -/
def shell (prior : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a,b)::ms =>
    let r := b - 1048576
    let t := a + r
    b >= 1048576 && facets.contains t &&
    (if prior.isEmpty then r == 0 else r != 0 && (bits r).length <= 3) &&
    !(prior.any (fun s => s &&& r == r)) &&
    (side a r).all (fun f => (prior.filter (fun s => s &&& f == f)).length == 1) &&
    shell (t :: prior) ms

def levels (ts : List Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::ms =>
    let next := side b a ++ ts.filter (fun t => t &&& a != a)
    let v := (bits (next.foldl (fun s t => s ||| t) 0)).length
    (4 * (next.length - v)) :: levels next ms

theorem input_check : facets.length = 170 ∧ facets.Pairwise (· ≠ ·) ∧
    facets.all (fun t => t < 1048576 && (bits t).length == 4) = true ∧
    facets.foldl (fun s t => s ||| t) 0 = 1048575 := by decide +kernel
#print axioms input_check

def m3 : List (Nat × Nat) := [(15,1048576),(11,1049088),(521,1048704),(9,1048708),(648,1064960),(136,1064964),(520,1064962),(515,1049600),(514,1065984),(16896,1049728),(1537,1572864),(16394,1179648),(147458,1114112),(16386,1115136),(17408,1114240),(16512,1114116),(132,1114113),(525824,1310720),(786944,1048832),(524800,1048833),(14,1048592),(641,1081344),(129,1146880),(65541,1056768),(65540,1073152),(65537,1089536),(32769,1057280),(73728,1097728)]
theorem orbit_3 :
    m3.length = 28 ∧ shell [] m3 = true ∧ replay facets m3 = true ∧
    levels facets m3 = [608,612,616,612,616,612,608,612,608,604,608,612,616,612,608,604,600,604,608,604,608,612,608,612,608,604,600,596] := by decide +kernel
#print axioms orbit_3

def m4 : List (Nat × Nat) := [(2129,1048576),(81,1179648),(131089,1572864),(17,1574912),(131137,1310720),(131073,1835008),(65,1312768),(655376,1056768),(524304,1058816),(10256,1048704),(2064,1048768),(2112,1310848),(2176,1318912),(262208,1179776)]
theorem orbit_4 :
    m4.length = 14 ∧ shell [] m4 = true ∧ replay facets m4 = true ∧
    levels facets m4 = [608,612,616,612,616,612,608,612,608,612,608,604,600,596] := by decide +kernel
#print axioms orbit_4

def m5 : List (Nat × Nat) := [(4131,1048576),(35,1310720),(262177,1064960),(33,1069056),(278529,1050624),(16385,1054720),(4097,1050626),(4130,1048704),(34,1310848),(262147,1572864),(262146,1572992),(130,1576960),(264193,1048640),(280576,1056768),(18432,1060864),(278528,1056800),(262176,1056896),(270336,1050752)]
theorem orbit_5 :
    m5.length = 18 ∧ shell [] m5 = true ∧ replay facets m5 = true ∧
    levels facets m5 = [608,612,616,612,616,612,608,612,608,612,608,604,608,612,608,604,600,596] := by decide +kernel
#print axioms orbit_5

def m6 : List (Nat × Nat) := [(2129,1048576),(81,1179648),(131137,1310720),(65,1312768),(264256,1048704),(262208,1179776),(2112,1048720),(264320,1056768),(2176,1056784),(131152,1052672),(131089,1572864),(17,1574912),(131073,1835008),(2064,1581056),(524304,1187840),(131088,1060864)]
theorem orbit_6 :
    m6.length = 16 ∧ shell [] m6 = true ∧ replay facets m6 = true ∧
    levels facets m6 = [608,612,616,612,616,612,608,612,608,612,616,612,608,604,600,596] := by decide +kernel
#print axioms orbit_6

def m8 : List (Nat × Nat) := [(8453,1048576),(261,1572864),(524545,1049088),(257,1057280),(524548,1048640),(260,1056832),(8448,1049152),(524293,1048578),(524292,1048642),(68,1056770),(524354,1081344),(66,1089536),(8256,1081856),(8704,1081345)]
theorem orbit_8 :
    m8.length = 14 ∧ shell [] m8 = true ∧ replay facets m8 = true ∧
    levels facets m8 = [608,612,616,612,616,612,608,612,608,604,608,604,600,596] := by decide +kernel
#print axioms orbit_8

def m10 : List (Nat × Nat) := [(1539,1048576),(1027,1050624),(3073,1572864),(1025,1573376),(515,1048584),(1538,1064960),(514,1064968),(16904,1048704),(16896,1049728),(520,1048705),(524801,1048832),(17410,1114112),(17408,1114240),(82048,1048580),(16512,1048588),(136,1048581),(9,1048582),(132,1114113),(81924,1056768),(16388,1056776),(65540,1056769),(65665,1081344),(129,1081856),(65537,1089536)]
theorem orbit_10 :
    m10.length = 24 ∧ shell [] m10 = true ∧ replay facets m10 = true ∧
    levels facets m10 = [608,612,616,612,616,620,616,620,616,612,616,620,616,620,616,612,608,604,608,604,600,604,600,596] := by decide +kernel
#print axioms orbit_10
end Poincare.Replay20

