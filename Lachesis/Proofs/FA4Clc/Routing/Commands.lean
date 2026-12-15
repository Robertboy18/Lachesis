import Proofs.FA4Clc.Plan

/-!
# Positions of synchronization instructions

List PCs in lane order. The named barriers and the two ends of the CLC
exchange occur even on lanes without matrix work. A visit to a masked key
uses a different softmax body. Only the peeled key has two Q loads.
The directions and phase numbers come from the decoded code and schedule.
-/

namespace Lachesis.FA4Clc.Proof.Routing

def prologue (a : Nat) : List Nat :=
  [153,173] ++
  if a < 8 then [1363]
  else if a < 12 then [5266,5271,5273]
  else if a = 12 then [732]
  else []

def peel (a : Nat) (won : Bool) : List Nat :=
  let elect := fun xs : List Nat => if won then xs else []
  if a < 8 then [1446,1449,2056,2669] ++ elect [2690] ++ [2697]
  else if a < 12 then [5392,5394,5395,5396]
  else if a = 12 then [815,819] ++ elect [885] ++ [886] ++ elect [946,950]
  else if a = 14 then
    [414,415] ++ elect [420,434,444] ++ [446,447] ++ elect [452,462,472] ++
    [479,480] ++ elect [485,496,506] ++ [511,512] ++ elect [517,530,540]
  else []

def repeatKey (a : Nat) (won masked : Bool) : List Nat :=
  let elect := fun xs : List Nat => if won then xs else []
  if a < 8 then
    if masked then [2857,3469,4083] ++ elect [4104] ++ [4110]
    else [4271,4486,5036] ++ elect [5057] ++ [5063]
  else if a < 12 then [5400,5403,5629,5630,5632,5859]
  else if a = 12 then [965,966,1003,1019] ++ elect [1084] ++ [1085,1115] ++ elect [1126,1183,1187]
  else if a = 14 then [553,554] ++ elect [559,574,584] ++ [593,594] ++ elect [599,612,622]
  else []

def tail (a : Nat) (won laneZero : Bool) : List Nat :=
  let elect := fun xs : List Nat => if won then xs else []
  if a < 8 then [5211,5212,5248]
  else if a < 12 then [5864,5868,5872,5873,6215,6216,6217,6220,6224,6225,6569,6570,6603,6650]
  else if a = 12 then
    elect [1202,1206] ++ [1210,1211,1248] ++ elect [1259] ++ [1260,1290] ++ elect [1301,1305] ++
      [1311,1347]
  else if a = 13 then [241,254,264,267,269,314]
  else if a = 14 then [634] ++ (if laneZero then [638] else []) ++ elect [642] ++ [644,691]
  else [324,331]

def draining (a : Nat) (won : Bool) : List Nat :=
  if a < 8 then [5256,5257]
  else if a < 12 then [6653,6655]
  else if a = 12 then [1353]
  else if a = 14 then [695,699,708,717,719] ++ (if won then [724] else [])
  else []

def commands (t : Nat) (won masked : Bool) : Cut → Cut → List Nat
  | .boot, .inner .. | .outer .., .inner .. => peel (t/32) won
  | .inner .., .inner .. => repeatKey (t/32) won masked
  | .inner .., .outer .. => tail (t/32) won (t%32 == 0)
  | .outer .., .exit => draining (t/32) won
  | _, _ => []

end Lachesis.FA4Clc.Proof.Routing
