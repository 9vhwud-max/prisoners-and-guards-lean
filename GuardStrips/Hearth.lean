import GuardStrips.BandLocal
import GuardStrips.DiagonalModel
import GuardStrips.HearthData

/-! The central seven offsets -3..3 are freely editable. The three
remaining offsets -4, 4 and 5 may lose ones. No assumption on cells
outside the ten-site readout: only visible bits enter each window. -/
namespace GuardStrips.Hearth
open Wider Rings
open Band (Reaches reach_combine)

abbrev I := Fin 10

abbrev M := Col 10

def raw (t j : Nat) := Diagonal.corner false 0 (6+t+j) (10+t)

def base (t j : Nat) := raw (t%10) j

def one (a : M) (j : Nat) := (a.val.testBit j).toNat

def crop (t : Nat) (a : M) : Bool :=
  (List.finRange 10).all fun i =>
    decide (1 ≤ i.val ∧ i.val ≤ 7) || decide (one a i.val ≤ base t i.val)

/-- s is the row number 0,1,2 in the window. j runs across its three
columns. In sheared coordinates the local mask index is i+j-s. -/
def pixel (a : M) (i s j : Nat) :=
  if s ≤ i+j ∧ i+j < s+10 then one a (i+j-s) else 0

def strip (a : M) (i s : Nat) :=
  pixel a i s 0 + pixel a i s 1 + pixel a i s 2

def rule (a b c : M) (i : I) : Bool :=
  if one b i.val = 0 then true else
    decide (strip a i.val 0 + (strip b i.val 1 + strip c i.val 2) ≤ 5)

def fits (a b c : M) := (List.finRange 10).all (rule a b c)

def table : Vector (Vector Nat 7) 10 :=
  Vector.ofFn fun i => Vector.ofFn fun d => permit fun a : M =>
    decide (strip a i.val 0 + d.val ≤ 5)

def universal : Nat := permit fun _ : M => true

def centre : Vector (Vector Nat 1024) 10 :=
  Vector.ofFn fun i => Vector.ofFn fun b : M => strip b i.val 1

def tail : Vector (Vector Nat 1024) 10 :=
  Vector.ofFn fun i => Vector.ofFn fun c : M => strip c i.val 2

def weights10 : Vector Nat 1024 := Vector.ofFn (pop (h:=10))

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

def keep (t : Nat) : Vector Bool 1024 :=
  Vector.ofFn (crop t)

def advance (t : Nat) (u : Layer 10) : Layer 10 :=
  let A := keep t
  let B := keep (t+1)
  let C := keep (t+2)
  let L := List.finRange 10
  let R : Vector Bins 1024 := Vector.ofFn fun b : M =>
    bins fun a : M => if A[a.val] then shift weights10[a.val] (read u a b) else none
  tab fun b c =>
    if B[b.val] && C[c.val] then pick R[b.val] (gateSet b c L) else none

theorem advance_spec (t u) (b c : M) (hb : crop (t+1) b) (hc : crop (t+2) c) :
    read (advance t u) b c =
      choose 1024 (fun a : M => if fits a b c then
        (if crop t a then shift (pop a) (read u a b) else none) else none) := by
  simp only [advance,read_tab,keep,weights10,Vector.getElem_ofFn,hb,hc,Bool.and_self,ite_true]
  exact pick_eq (gateSet_eq b c _)

theorem reach_choose {s : Nat} {f : M → Best} {a : M} (ha : Reaches s (f a)) :
    Reaches s (choose 1024 f) := by
  suffices aux : ∀ l : List M, a ∈ l → Reaches s (collect l f) from
    aux _ (List.mem_finRange a)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h
    apply reach_combine
    rcases List.mem_cons.mp h with rfl | tail
    · exact Or.inl ha
    · exact Or.inr (ih tail)

theorem advance_le {t u s} {a b c : M} (ha : crop t a)
    (hb : crop (t+1) b) (hc : crop (t+2) c) (h : fits a b c)
    (r : Reaches s (read u a b)) :
    Reaches (s+pop a) (read (advance t u) b c) := by
  rw [advance_spec t u b c hb hc]
  apply reach_choose (a:=a)
  obtain ⟨j,z,e,le⟩ := r
  simp only [ha,h,ite_true,e,shift]
  exact ⟨_,_,rfl,Nat.add_le_add_right le _⟩

def rounds (u : Layer 10) : Nat → Layer 10
  | 0 => u
  | t+1 => advance t (rounds u t)

/-- The potential is two bits per ordered pair. The data are untrusted
until the inequality has been checked for every endpoint. -/
def quota := 59

def project (b : Best) : Nat :=
  match b with
  | none => 0
  | some (s,_) => s - quota

def potential : Grid 10 Nat :=
  tab fun a b => (((coefficients[a.val]?).getD 0) >>> (2*b.val)) % 4

def initial : Layer 10 :=
  let p := potential
  tab fun a b => some (read p a b,false)

def test : Bool :=
  let u := rounds initial 10
  let p := potential
  (List.finRange 1024).all fun a : M =>
    (List.finRange 1024).all fun b : M =>
      decide (project (read u a b) ≤ read p a b)

end GuardStrips.Hearth
