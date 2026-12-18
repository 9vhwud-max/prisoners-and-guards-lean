import GuardStrips.BridgeArea

/-! Restricted optima and transfer to unrestricted squares. -/
namespace GuardStrips.SquareHall.Bridge
open Rings Wing Hall Arms
variable {n : Nat} {f : Field}

theorem root (hn : 20≤n) (ok : legal n f) :
    total n f ≤ total n (reference n) + debt n f + 10920 + 100*Nat.sqrt (exterior n f) + 100 := by
  let x := total n f - (total n (reference n) + debt n f + 10920)
  let t := Nat.sqrt (exterior n f)+1
  have b : exterior n f < t*t := Nat.lt_succ_sqrt _
  have e : x^2 ≤ 9984*exterior n f := area hn ok
  rw [Nat.pow_two] at e
  have a : x ≤ 100*t := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [Nat.mul_mul_mul_comm]
    omega
  unfold x t at a
  omega

theorem local_root (hn : 20≤n) (ok : legal n f) :
    total n f ≤ total n (reference n) + price n f + 11020 + 100*Nat.sqrt (exterior n f) := by
  have := root hn ok
  have := debt_le hn ok
  omega

theorem near_iff (F : Nat → Field) (h : Near F) (a : SmallArea (fun n => exterior n (F n))) :
    Fifth Digits.square ↔ Small (fun n => debt n (F n)) := by
  constructor
  · intro rate c
    refine ⟨20,?_⟩
    intro n hn
    have m : debt n (F n) ≤ 0 :=
      defect_le_iff.mpr (regular_iff.mpr (fifth_stable rate) n hn _ (h.1 n hn))
    change c * debt n (F n) ≤ n
    rw [Nat.eq_zero_of_le_zero m,Nat.mul_zero]
    omega
  intro b
  apply fifth_squeeze _ _ (add_small h.2 (add_small b (small_root a))) 55100 500
  intro n hn
  have r := root hn (h.1 n hn)
  have e := BandRepair.repaired_count n hn
  unfold reference at r
  exact ⟨Corner.linear_surplus n hn,by omega⟩

theorem local_fifth (F : Nat → Field) (h : Near F) (a : SmallArea (fun n => exterior n (F n)))
    (p : Small (fun n => price n (F n))) : Fifth Digits.square := by
  apply (near_iff F h a).mpr
  apply small_dom p 0 1
  intro n hn
  simpa using debt_le hn (h.1 n hn)

def Meets (n a b : Nat) (f : Field) := exterior n f ≤ a ∧ price n f ≤ b

theorem reference_meets (n a b : Nat) : Meets n a b (reference n) := by
  have e : plus n (reference n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p h
    have := extras_mem.mp h
    omega
  unfold Meets exterior price requests
  rw [e]
  have u : select ([] : List Point) (regular n) = [] := rfl
  rw [u,count_nil,count_nil]
  simp

private theorem extremum (n a b : Nat) :
    ∃ s, 20 ≤ n → (∃ f, legal n f ∧ Meets n a b f ∧ total n f=s) ∧
      ∀ g, legal n g → Meets n a b g → total n g ≤ s := by
  by_cases hn : 20 ≤ n
  · have ub := (exact_square n (by omega)).1
    have ok : legal n (reference n) := BandRepair.repaired_legal n hn
    obtain ⟨s,hit,H⟩ := greatest (fun z => ∃ g, legal n g ∧ Meets n a b g ∧ total n g=z)
      (Digits.square n) ⟨_,ub _ ok,_,ok,reference_meets n a b,rfl⟩
    exact ⟨s,fun _ => ⟨hit,fun g h c => H _ (ub _ h) ⟨g,h,c,rfl⟩⟩⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

noncomputable def maximum (n a b : Nat) := Classical.choose (extremum n a b)

theorem maximum_spec (n a b : Nat) (hn : 20≤n) :
    (∃ f, legal n f ∧ Meets n a b f ∧ total n f = maximum n a b) ∧
      ∀ g, legal n g → Meets n a b g → total n g ≤ maximum n a b :=
  Classical.choose_spec (extremum n a b) hn

theorem restricted (a b : Nat → Nat) (ha : SmallArea a) (hb : Small b) :
    Fifth (fun n => maximum n (a n) (b n)) := by
  apply fifth_squeeze _ _ (add_small hb (small_root ha)) 55100 500
  intro n hn
  obtain ⟨⟨f,ok,⟨u,v⟩,eq⟩,H⟩ := maximum_spec n (a n) (b n) hn
  have low := H (reference n) (BandRepair.repaired_legal n hn) (reference_meets _ _ _)
  have e := BandRepair.repaired_count n hn
  have c := Corner.adjustment_le n
  have high := local_root hn ok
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

end GuardStrips.SquareHall.Bridge
