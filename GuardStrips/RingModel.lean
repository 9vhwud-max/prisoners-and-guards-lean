import Std

/-! Concentric width-five frames, using zero-based (column,row) coordinates.
A one is a prisoner. The side parameter e is parity (0 even, 1 odd).
The four disjoint arms of a frame are related by quarter-turns. -/
namespace GuardStrips.Rings

def oddCorner : List (List Nat) :=
  [[1,1,1,1,1], [0,0,0,0,0], [1,1,1,1,1], [1,0,1,0,1], [1,0,1,0,1]]

def evenCorner : List (List Nat) :=
  [[1,1,1,1,1,1], [1,0,0,0,0,0], [1,0,1,1,1,1],
   [1,0,1,0,0,1], [1,0,1,1,1,0], [1,0,1,0,0,0]]

def bitAt (mat : List (List Nat)) (x y : Nat) : Nat :=
  ((mat[y]?.getD [])[x]?).getD 0

/-- A top arm contains the top left 5×5 corner but not the top right one.
x,y,r are distances to the left, top and right edges, respectively. -/
def arm (cut : Bool) (e x y r : Nat) : Nat :=
  if cut && x == 0 && y == (if e = 0 then 0 else 3) then 0
  else if e = 0 ∧ x < 6 then bitAt evenCorner x y
  else if e = 0 ∧ r = 5 then bitAt evenCorner y 5
  else if x < 5 then bitAt oddCorner x y
  else if y = 0 ∨ y = 2 then 1
  else if y = 1 then 0
  else (x+e) % 2

def ring (cut : Bool) (e l t r b : Nat) : Nat :=
  if t < 5 ∧ 5 ≤ r then arm cut e l t r
  else if r < 5 ∧ 5 ≤ b then arm cut e t r b
  else if b < 5 ∧ 5 ≤ l then arm cut e r b l
  else if l < 5 ∧ 5 ≤ t then arm cut e b l t
  else 0

def inside (n x y : Nat) : Prop :=
  5 ≤ x ∧ 5 ≤ y ∧ x + 5 < n ∧ y + 5 < n

instance (n x y : Nat) : Decidable (inside n x y) := by unfold inside; infer_instance

/-- Stand-alone boards, row masks, bit zero at the left.
Side 17: VerifyHash release 299. Side 21: Howard, Ionascu and Woolbright,
Fig. 16. See docs/PRIOR_ART_V2.md for provenance. -/
def smallBoards : List (List Nat) :=
  [
    [],
    [1],
    [3, 0],
    [7, 0, 7],
    [15, 0, 15, 0],
    [31, 0, 31, 0, 31],
    [63, 0, 63, 45, 0, 63],
    [127, 0, 127, 0, 127, 0, 127],
    [165, 189, 165, 173, 181, 165, 189, 165],
    [511, 0, 511, 341, 84, 341, 511, 0, 511],
    [661, 757, 669, 738, 669, 741, 285, 741, 701, 677],
    [1453, 1317, 1533, 1317, 1453, 1365, 1453, 1317, 1533, 1317, 1453],
    [2046, 2049, 3069, 2725, 2717, 2917, 2669, 2965, 2645, 3069, 2049, 2046],
    [5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285],
    [8190, 8193, 12285, 10917, 10909, 11749, 10557, 12069, 10733, 11861, 10581, 12285, 8193, 8190],
    [23405, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 23405],
    [32766, 32769, 49149, 43685, 43677, 47077, 42013, 48613, 41917, 48165, 42989, 47445, 42325, 49149, 32769, 32766],
    [90101, 90125, 85989, 96957, 84645, 96957, 85989, 94237, 85989, 96957, 84645, 96957, 84645, 96957, 85989, 90125, 90101],
    [131070, 131073, 196605, 174757, 174749, 188389, 167997, 194501, 169341, 193861, 169917, 192549, 172013, 189781, 169301, 196605, 131073, 131070],
    [360447, 327680, 393215, 333140, 382293, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 349533, 87365, 524285, 5, 524277],
    [524286, 524289, 786429, 699045, 699037, 753125, 673085, 777637, 676541, 777957, 676637, 775397, 688061, 753829, 687981, 759125, 677205, 786429, 524289, 524286],
    [1441781, 1441805, 1376229, 1551037, 1354405, 1551037, 1376229, 1507357, 1376229, 1551037, 1354405, 1551037, 1376229, 1507357, 1376229, 1551037, 1354405, 1551037, 1376229, 1441805, 1441781]]

/-- Embedded cores of side 12 to 21. Indices below 12 are unused. -/
def cores : List (List Nat) :=
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [4095, 2049, 3069, 2725, 2717, 2917, 2669, 2965, 2645, 3069, 2049, 4095],
    [5917, 5349, 6077, 5285, 6077, 5349, 5917, 5349, 6077, 5285, 6077, 5349, 5917],
    [16383, 8193, 12285, 10917, 10909, 11749, 10557, 12069, 10733, 11861, 10581, 12285, 8193, 16383],
    [32767, 0, 32767, 21845, 21845, 21845, 32767, 0, 32767, 21845, 21845, 21845, 32767, 0, 32767],
    [65535, 32769, 49149, 43685, 43677, 47077, 42013, 48613, 41917, 48165, 42989, 47445, 42325, 49149, 32769, 65535],
    [85989, 94237, 85989, 96957, 84645, 96957, 85989, 94237, 85989, 96957, 84645, 96957, 118759, 12312, 122871, 81925, 98301],
    [262143, 131073, 196605, 174757, 174749, 188389, 167997, 194501, 169341, 193861, 169917, 192549, 172013, 189781, 169301, 196605, 131073, 262143],
    [393215, 327680, 393215, 333141, 382293, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 349533, 349509, 524285, 5, 524285],
    [1048575, 524289, 786429, 699045, 699037, 753125, 673085, 777637, 676541, 777957, 676637, 775397, 688061, 753829, 687981, 759125, 677205, 786429, 524289, 1048575],
    [2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151]]

def seed (cut : Bool) (n x y : Nat) : Nat :=
  let rows := if cut then smallBoards else cores
  (((rows[n]?.getD [])[y]?).getD 0).testBit x |>.toNat

def paint (cut : Bool) (n x y : Nat) : Nat :=
  if n < 22 then seed cut n x y
  else if inside n x y then paint false (n-10) (x-5) (y-5)
  else ring cut (n%2) x y (n-1-x) (n-1-y)
termination_by n
decreasing_by omega

def total (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  ((List.range n).map fun y => ((List.range n).map fun x => f x y).sum).sum

end GuardStrips.Rings
