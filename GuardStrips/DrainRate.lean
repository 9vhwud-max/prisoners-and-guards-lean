import GuardStrips.DrainObstruction
import GuardStrips.TwinPaid
import GuardStrips.RigidCutPrice
import GuardStrips.BridgeRate

/-! Combine the local, phase and separator certificates. The budget
is deliberately not the true defect: testing the three sectors
separately provides upper bounds even without solving their union. -/
namespace GuardStrips.SquareHall.DrainBoard
open Rings Wing Hall Arms RigidCut Bridge
variable {n : Nat} {f : Field}

/-- Number of synchronous rounds is arbitrary, including zero. -/
noncomputable def price (k n : Nat) (f : Field) :=
  min (min (Bank.price n f) (pressure n f))
    (min (budget n f (Active n f) k) (budget n f (trimmed n f) k))

theorem sandwich (hn : 20≤n) (ok : legal n f) (k : Nat) :
    Bridge.debt n f ≤ price k n f ∧ price k n f ≤ Bridge.price n f := by
  have a := debt_pressure hn ok
  have b := Bank.debt_bound hn ok (Twin.paid hn ok)
  have c := Bank.improves n f
  have u := DrainBoard.debt_le hn ok (R:=Active n f) (fun _ _ m => m.1)
    (fun _ _ m => active_close m) k
  have v := DrainBoard.debt_le hn ok (R:=trimmed n f) (fun _ _ m => m)
    (fun _ _ m => active_close m.1) k
  unfold price
  omega

theorem area_price (hn : 20≤n) (ok : legal n f) (k : Nat) :
    (total n f - (total n (reference n) + price k n f + 10920))^2 ≤ 9984*exterior n f := by
  have := (sandwich hn ok k).1
  refine Nat.le_trans ?_ (area hn ok)
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem root_price (hn : 20≤n) (ok : legal n f) (k : Nat) :
    total n f ≤ total n (reference n) + price k n f + 11020 + 100*Nat.sqrt (exterior n f) := by
  have := root hn ok
  have := (sandwich hn ok k).1
  omega

theorem sufficient (F : Nat → Field) (h : Near F) (a : SmallArea (fun n => exterior n (F n)))
    (k : Nat → Nat) (b : Small (fun n => price (k n) n (F n))) : Fifth Digits.square := by
  apply (near_iff F h a).mpr
  apply small_dom b 0 1
  intro n hn
  simpa using (sandwich hn (h.1 n hn) (k n)).1

variable (k : Nat)
def Meets (n a b : Nat) (f : Field) := exterior n f ≤ a ∧ price k n f ≤ b

theorem reference_meets (n a b : Nat) : Meets k n a b (reference n) := by
  have z := Bridge.reference_meets n a 0
  have t : price k n (reference n) ≤ Bridge.price n (reference n) :=
    Nat.le_trans (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)) (Bank.improves _ _)
  exact ⟨z.1,Nat.le_trans t (Nat.le_trans z.2 (Nat.zero_le _))⟩

private theorem extremum (n a b : Nat) :
    ∃ s, 20 ≤ n → (∃ f, legal n f ∧ Meets k n a b f ∧ total n f=s) ∧
      ∀ g, legal n g → Meets k n a b g → total n g ≤ s := by
  by_cases hn : 20 ≤ n
  · have ub := (exact_square n (by omega)).1
    have ok : legal n (reference n) := BandRepair.repaired_legal n hn
    obtain ⟨s,hit,H⟩ := greatest (fun z => ∃ g, legal n g ∧ Meets k n a b g ∧ total n g=z)
      (Digits.square n) ⟨_,ub _ ok,_,ok,reference_meets k n a b,rfl⟩
    exact ⟨s,fun _ => ⟨hit,fun g h c => H _ (ub _ h) ⟨g,h,c,rfl⟩⟩⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

noncomputable def maximum (n a b : Nat) := Classical.choose (extremum k n a b)

theorem maximum_spec (n a b : Nat) (hn : 20≤n) :
    (∃ f, legal n f ∧ Meets k n a b f ∧ total n f = maximum k n a b) ∧
      ∀ g, legal n g → Meets k n a b g → total n g ≤ maximum k n a b :=
  Classical.choose_spec (extremum k n a b) hn

theorem restricted (a b : Nat → Nat) (ha : SmallArea a) (hb : Small b) :
    Fifth (fun n => maximum k n (a n) (b n)) := by
  apply fifth_squeeze _ _ (add_small hb (small_root ha)) 55100 500
  intro n hn
  obtain ⟨⟨f,ok,⟨u,v⟩,eq⟩,H⟩ := maximum_spec k n (a n) (b n) hn
  have low := H (reference n) (BandRepair.repaired_legal n hn) (reference_meets k _ _ _)
  have e := BandRepair.repaired_count n hn
  have c := Corner.adjustment_le n
  have high := root_price hn ok k
  have z : Nat.sqrt (exterior n f) ≤ Nat.sqrt (a n) := by
    apply Nat.le_of_not_gt
    intro d
    have p := Nat.mul_self_le_mul_self_iff.mpr (show Nat.sqrt (a n) + 1 ≤
      Nat.sqrt (exterior n f) from d)
    have := Nat.sqrt_le (exterior n f)
    have : a n < (Nat.sqrt (a n)+1)*(Nat.sqrt (a n)+1) := Nat.lt_succ_sqrt _
    omega
  unfold reference at high low
  constructor <;> omega

end GuardStrips.SquareHall.DrainBoard
