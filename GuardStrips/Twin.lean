import GuardStrips.LedgeWalk
import GuardStrips.TwinData

/-! A second right-hand interface transfer. Blank two periodic classes
of outer bits globally before sampling; all other window rules and the
five editable columns are unchanged. -/
namespace GuardStrips.Twin
open Band Wider
open Ledge (base one fits gateSet gateSet_eq weights9)

def blank (t i : Nat) := (t%10=7 ∧ i=7) ∨ (t%10=2 ∧ i=8)
instance (t i : Nat) : Decidable (blank t i) := by unfold blank;infer_instance

def baseline (t i : Nat) := if blank t i then 0 else base false t i

def cut (t : Nat) (a : M) : Bool :=
  (List.finRange 9).all fun i =>
    decide (2 ≤ i.val ∧ i.val ≤ 6) || decide (one a i.val ≤ baseline t i.val)

def keep (t : Nat) : Vector Bool 512 :=
  Vector.ofFn (cut t)

def advance (t : Nat) (u : Layer 9) : Layer 9 :=
  let A := keep t
  let B := keep (t+1)
  let C := keep (t+2)
  let L := List.finRange 9
  let R : Vector Bins 512 := Vector.ofFn fun b : M =>
    bins fun a : M => if A[a.val] then shift weights9[a.val] (read u a b) else none
  tab fun b c =>
    if B[b.val] && C[c.val] then pick R[b.val] (gateSet b c L) else none

theorem advance_spec (t u) (b c : M) (hb : cut (t+1) b) (hc : cut (t+2) c) :
    read (advance t u) b c =
      choose 512 (fun a : M => if fits a b c then
        (if cut t a then shift (pop a) (read u a b) else none) else none) := by
  simp only [advance,read_tab,keep,weights9,Vector.getElem_ofFn,hb,hc,Bool.and_self,ite_true]
  exact pick_eq (gateSet_eq b c _)

theorem advance_le {t u s} {a b c : M} (ha : cut t a)
    (hb : cut (t+1) b) (hc : cut (t+2) c) (h : fits a b c)
    (r : Reaches s (read u a b)) :
    Reaches (s+pop a) (read (advance t u) b c) := by
  rw [advance_spec t u b c hb hc]
  apply reach_choose (a:=a)
  obtain ⟨j,z,e,le⟩ := r
  simp only [ha,h,ite_true,e,shift]
  exact ⟨_,_,rfl,Nat.add_le_add_right le _⟩

def rounds (u : Layer 9) : Nat → Layer 9
  | 0 => u
  | t+1 => advance t (rounds u t)

def quota := 51

def project (b : Best) : Nat :=
  match b with
  | none => 0
  | some (s,_) => s - quota

def potential : Grid 9 Nat :=
  tab fun a b => (((coefficients[a.val]?).getD 0) >>> (2*b.val)) % 4

def initial : Layer 9 :=
  let p := potential
  tab fun a b => some (read p a b,false)

def test : Bool :=
  let u := rounds initial 10
  let p := potential
  (List.finRange 512).all fun a : M =>
    (List.finRange 512).all fun b : M =>
      decide (project (read u a b) ≤ read p a b)

end GuardStrips.Twin
