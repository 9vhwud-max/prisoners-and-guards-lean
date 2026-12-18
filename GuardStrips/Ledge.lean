import GuardStrips.BandLocal
import GuardStrips.DiagonalModel
import GuardStrips.LedgeData

/-! A sheared nine-site row. Indices 2..6 (offsets 4..8) are free;
the other four indices may lose prisoners but may not gain them.
We impose the degree-eight bound only on the visible part of each
window. In particular no hidden boundary condition enters the test. -/
namespace GuardStrips.Ledge
open Band Wider Rings

abbrev I := Fin 9

def raw (flip : Bool) (t j : Nat) :=
  if flip then Diagonal.corner false 0 t (t+2+j)
  else Diagonal.corner false 0 (t+2+j) t

def base (v : Bool) (t j : Nat) := raw v (t%10) j

def one (a : M) (j : Nat) := (a.val.testBit j).toNat

def crop (v : Bool) (t : Nat) (a : M) : Bool :=
  (List.finRange 9).all fun i =>
    decide (2 ≤ i.val ∧ i.val ≤ 6) || decide (one a i.val ≤ base v t i.val)

/-- s is the row number 0,1,2 in the window. j runs across its three
columns. In sheared coordinates the local mask index is i+j-s. -/
def pixel (a : M) (i s j : Nat) :=
  if s ≤ i+j ∧ i+j < s+9 then one a (i+j-s) else 0

def strip (a : M) (i s : Nat) :=
  pixel a i s 0 + pixel a i s 1 + pixel a i s 2

def rule (a b c : M) (i : I) : Bool :=
  if one b i.val = 0 then true else
    decide (strip a i.val 0 + (strip b i.val 1 + strip c i.val 2) ≤ 5)

def fits (a b c : M) := (List.finRange 9).all (rule a b c)

def table : Vector (Vector Nat 7) 9 :=
  Vector.ofFn fun i => Vector.ofFn fun d => permit fun a : M =>
    decide (strip a i.val 0 + d.val ≤ 5)

def universal : Nat := permit fun _ : M => true

def centre : Vector (Vector Nat 512) 9 :=
  Vector.ofFn fun i => Vector.ofFn fun b : M => strip b i.val 1

def tail : Vector (Vector Nat 512) 9 :=
  Vector.ofFn fun i => Vector.ofFn fun c : M => strip c i.val 2

def weights9 : Vector Nat 512 := Vector.ofFn (pop (h:=9))

def gate (b c : M) (i : I) : Nat :=
  if one b i.val = 0 then universal else
    let d := min (centre[i.val][b.val] + tail[i.val][c.val]) 6
    table[i.val][d]'(by unfold d; omega)

def gateSet (b c : M) (l : List I) : Nat :=
  l.foldr (fun i u => gate b c i &&& u) universal

theorem gate_eq (b c : M) (i : I) :
    gate b c i = permit fun a : M => rule a b c i := by
  by_cases h : one b i.val = 0
  · simp [gate,h,rule,universal]
  simp only [gate,h,ite_false,table,centre,tail,Vector.getElem_ofFn]
  apply congrArg permit
  funext a
  simp only [rule,h,ite_false]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (show strip a i.val 0 + min (strip b i.val 1 + strip c i.val 2) 6 ≤ 5 ↔
    strip a i.val 0 + (strip b i.val 1 + strip c i.val 2) ≤ 5 from by omega)

theorem gateSet_eq (b c : M) (l : List I) :
    gateSet b c l = permit fun a : M => l.all (rule a b c) := by
  induction l with
  | nil => simp only [gateSet, universal, List.foldr_nil, List.all_nil]
  | cons i l ih =>
    change gate _ _ _ &&& gateSet _ _ _ = _
    rw [ih,gate_eq,permit_and]
    simp only [List.all_cons]

def keep (v : Bool) (t : Nat) : Vector Bool 512 :=
  Vector.ofFn (crop v t)

def advance (v : Bool) (t : Nat) (u : Layer 9) : Layer 9 :=
  let A := keep v t
  let B := keep v (t+1)
  let C := keep v (t+2)
  let L := List.finRange 9
  let R : Vector Bins 512 := Vector.ofFn fun b : M =>
    bins fun a : M => if A[a.val] then shift weights9[a.val] (read u a b) else none
  tab fun b c =>
    if B[b.val] && C[c.val] then pick R[b.val] (gateSet b c L) else none

theorem advance_spec (v t u) (b c : M) (hb : crop v (t+1) b) (hc : crop v (t+2) c) :
    read (advance v t u) b c =
      choose 512 (fun a : M => if fits a b c then
        (if crop v t a then shift (pop a) (read u a b) else none) else none) := by
  simp only [advance,read_tab,keep,weights9,Vector.getElem_ofFn,hb,hc,Bool.and_self,ite_true]
  exact pick_eq (gateSet_eq b c _)

theorem advance_le {v t u s} {a b c : M} (ha : crop v t a)
    (hb : crop v (t+1) b) (hc : crop v (t+2) c) (h : fits a b c)
    (r : Reaches s (read u a b)) :
    Reaches (s+pop a) (read (advance v t u) b c) := by
  rw [advance_spec v t u b c hb hc]
  apply reach_choose (a:=a)
  obtain ⟨j,z,e,le⟩ := r
  simp only [ha,h,ite_true,e,shift]
  exact ⟨_,_,rfl,Nat.add_le_add_right le _⟩

def rounds (v : Bool) (u : Layer 9) : Nat → Layer 9
  | 0 => u
  | t+1 => advance v t (rounds v u t)

/-- The supplied potential is one bit per ordered pair of masks.
It is not assumed correct: all transfer inequalities are checked. -/
def quota (v : Bool) := if v then 54 else 53

def project (v : Bool) (b : Best) : Nat :=
  match b with
  | none => 0
  | some (s,_) => s - quota v

def potential (v : Bool) : Grid 9 Nat :=
  let data := if v then leftData else rightData
  tab fun a b => ((data[a.val]?).getD 0).testBit b.val |>.toNat

def initial (v : Bool) : Layer 9 :=
  let p := potential v
  tab fun a b => some (read p a b,false)

def test (v : Bool) : Bool :=
  let u := rounds v (initial v) 10
  let p := potential v
  (List.finRange 512).all fun a : M =>
    (List.finRange 512).all fun b : M =>
      decide (project v (read u a b) ≤ read p a b)

end GuardStrips.Ledge
