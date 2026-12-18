import GuardStrips.BulkCut
import GuardStrips.RadiusDebt

/-!
# Exact recovery of global credit on a thin diagonal belt

The canonical plan agrees with the square reference on the entire
arm. The only artificial holes are those put in by terminal clearing;
even for a core of side 29 their diagonal gap is at most 15.
-/
namespace GuardStrips.Arms.Exchange
open Rings Band

theorem gap_locate {n t x : Nat} (v h : Bool) (z : zone n t x) :
    SquareHall.gap n (SquareHall.locate n (v,h,t,x)) = gap n (v,h,t,x) := by
  unfold zone at z
  cases v <;> cases h <;> simp [SquareHall.gap,SquareHall.locate,gap] <;> omega

theorem terminal_gap {n t x : Nat} (v h : Bool) (z : zone n t x)
    (last : t+1=5*blocks n) : gap n (v,h,t,x) ≤ 15 := by
  unfold zone blocks at *
  simp only [gap]
  omega

private theorem outside {n w r : Nat} {f : Field} (hn : 20 ≤ n)
    (belt : SquareHall.Belt n w f) (hr : max w 15 ≤ r)
    {v h : Bool} {t x : Nat} (z : zone n t x) (far : r < gap n (v,h,t,x)) :
    graft n f (Witness.plan n) v h t x = target (Witness.plan n) v h t x := by
  have valid : SquareHall.locate n (v,h,t,x) ∈ SquareHall.cells n := by
    apply SquareHall.cells_mem.mpr
    unfold zone at z
    cases v <;> cases h <;> simp [SquareHall.locate] <;> omega
  have eq : actual n f v h t x = target (Witness.plan n) v h t x := by
    rw [← Witness.matches_plan n hn v h t x z.1 z.2.1 z.2.2,
      SquareHall.site_eq,SquareHall.site_eq]
    exact belt _ valid (by rw [gap_locate v h z]; omega)
  have short : t+1≠5*blocks n := by
    intro e
    have := terminal_gap v h z e
    omega
  simp [graft,z,short,eq]

theorem belt_local (n w : Nat) (hn : 20 ≤ n) (f : Field) (belt : SquareHall.Belt n w f)
    (r : Nat) (hr : max w 15 ≤ r) :
    localHoles n f (Witness.plan n) r = holes n f (Witness.plan n) ∧
    localSurplus n f (Witness.plan n) r = surplus n f (Witness.plan n) := by
  constructor
  · apply List.filter_eq_self.mpr
    rintro ⟨v,h,t,x⟩ mem
    obtain ⟨z,ineq⟩ := holes_mem.mp mem
    apply decide_eq_true
    exact Nat.le_of_not_gt fun far => Nat.ne_of_lt ineq (outside hn belt hr z far)
  · apply List.filter_eq_self.mpr
    rintro ⟨v,h,t,x⟩ mem
    obtain ⟨z,ineq⟩ := surplus_mem.mp mem
    apply decide_eq_true
    exact Nat.le_of_not_gt fun far => Nat.ne_of_lt ineq (outside hn belt hr z far).symm

theorem radius_belt (n w : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (belt : SquareHall.Belt n w f) (r : Nat) (hr : max w 15 ≤ r) :
    localDefect n f (Witness.plan n) r = credits n f (Witness.plan n) := by
  apply Nat.le_antisymm (radius_upper n hn f ok _ r)
  have a := radius_lower n f (Witness.plan n) r
  rw [(belt_local n w hn f belt r hr).1,full_size n hn f ok] at a
  omega

theorem debt_belt (n w : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (belt : SquareHall.Belt n w f) (r : Nat) (hr : max w 15 ≤ r) :
    radiusDebt r n f (Witness.plan n) = debt n f (Witness.plan n) := by
  unfold radiusDebt debt
  rw [radius_belt n w hn f ok belt r hr]

theorem belt_iff (w : Nat → Nat) (F : Nat → Field)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (belt : ∀ n, 20 ≤ n → SquareHall.Belt n (w n) (F n))
    (near : Small (fun n => Digits.square n - total n (F n))) :
    Fifth Digits.square ↔ Small (fun n => radiusDebt (max (w n) 15) n (F n) (Witness.plan n)) := by
  rw [radius_iff (fun n => max (w n) 15) F Witness.plan ok near]
  constructor
  · intro h
    refine ⟨h,fun c => ⟨20,?_⟩⟩
    intro n hn
    dsimp only
    rw [radius_belt n (w n) hn (F n) (ok n hn) (belt n hn) _ (Nat.le_refl _)]
    simp
  · exact And.left

end GuardStrips.Arms.Exchange
