import GuardStrips.BandData
import GuardStrips.BandLocal

/-! A byte of potential for each ordered pair of nine-bit masks.
The table is untrusted: all four Bellman inequalities are checked in full. -/

namespace GuardStrips.Band

def phi (a b : M) : Nat :=
  (data[a.val]?.getD 0 >>> (8*b.val)) % 256

def initial : Layer 9 := tab (fun a b => some (phi a b,false))

def pass (p : Phase) : Layer 9 :=
  run (run (run (run (run initial p 1) p 2) p 3) p 4) p 5

def Accept (t : Best) (v : Nat) : Prop :=
  match t with
  | none => True
  | some (z,_) => z ≤ v+53

instance (t : Best) (v : Nat) : Decidable (Accept t v) := by
  match t with
  | none => exact isTrue trivial
  | some (z,_) => exact inferInstanceAs (Decidable (z ≤ v+53))

def testPhase (p : Phase) : Bool :=
  let u := pass p
  (List.finRange 512).all (fun a : M =>
    (List.finRange 512).all fun b : M => decide (Accept (read u a b) (phi a b)))

theorem potentials : (List.finRange 512).all (fun a : M =>
    (List.finRange 512).all fun b : M => decide (phi a b ≤ 5)) = true := by
  native_decide

theorem phase0 : testPhase 0 = true := by native_decide
theorem phase1 : testPhase 1 = true := by native_decide
theorem phase2 : testPhase 2 = true := by native_decide
theorem phase3 : testPhase 3 = true := by native_decide

theorem phi_le (a b : M) : phi a b ≤ 5 := by
  have e := potentials
  simp only [List.all_eq_true,List.mem_finRange,decide_eq_true_eq,forall_const] at e
  exact e a b


end GuardStrips.Band
