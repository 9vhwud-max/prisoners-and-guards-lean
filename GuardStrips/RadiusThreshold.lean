import GuardStrips.RadiusEight
import GuardStrips.RadiusDebt
import GuardStrips.EdgeHall
import GuardStrips.EdgeHallMatching

/-!
# A sharp one-site transition for the edge switches

Every plan leaves a linear residual through radius eight. The canonical
plan pays it in full from radius nine on. This is a threshold for the
displayed near-reference family, not for arbitrary optimal boards.
-/
namespace GuardStrips.Arms.EdgeSwitch
open Rings Band Exchange

/-- Each switch forces a distinct unit of defect to lie beyond the first
four offsets. Even the central component of terminal clearing remains. -/
theorem radius8_gap (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    m + centralLoss n (board n m) + localDefect n (board n m) p 8 ≤
      credits n (board n m) p := by
  have := local_pairs n m hn p 8 (by decide)
  have := radius8_identity n (board n m) p
  have := missing_eq_extra n m hn p
  have := credit_covers n m hn p
  omega

theorem radius8_strong (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    2*(m + centralLoss n (board n m)) ≤ radiusDebt 8 n (board n m) p + 228 := by
  have ok := board_legal n m hn
  have := board_count n m hn
  have := BandRepair.repaired_count n (by omega)
  have := Corner.adjustment_le n
  have := (two_sided n (by omega) _ ok p).1
  have := radius8_gap n m hn p
  unfold radiusDebt
  omega

theorem radius8_lower (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    2*m ≤ radiusDebt 8 n (board n m) p + 260 := by
  have := radius8_strong n m hn p
  omega

/-- In the canonical plan D_8 counts just the holes due to clearing
the retained face. It stays bounded regardless of the switch count. -/
theorem radius8_bounded (n m : Nat) (hn : 20*m+20 ≤ n) :
    localDefect n (board n m) (Witness.plan n) 8 ≤ 16 := by
  have := radius8_le n (by omega) _ (board_legal n m hn) (Witness.plan n)
  have := (rim_exact n m hn).2
  have := local_pairs_exact n m hn 8 (by decide)
  omega

theorem radius9_defect (n m : Nat) (hn : 20*m+20 ≤ n) :
    m ≤ localDefect n (board n m) (Witness.plan n) 9 := by
  have e := local_pairs_exact n m hn 9 (by decide)
  rw [radius_count] at e
  change _ = amount n (gain n (board n m) (Witness.plan n) (nine n)) at e
  have := gain_nine n m hn
  omega

theorem radius9_zero (n m : Nat) (hn : 20*m+20 ≤ n) :
    radiusDebt 9 n (board n m) (Witness.plan n) = 0 := by
  have := radius9_defect n m hn
  unfold radiusDebt
  rw [no_over n m hn,(rim_exact n m hn).1]
  omega

theorem radius8_not_small (p : Nat → Plan) :
    ¬Small (fun n => radiusDebt 8 n (layout n) (p n)) := by
  intro small
  obtain ⟨N,H⟩ := small 11
  let n := N+30000
  have hn : 20*size n+20 ≤ n := by unfold size n; omega
  have a : 11*radiusDebt 8 n (board n (size n)) (p n) ≤ n := H n (by unfold n; omega)
  have b := radius8_strong n _ hn (p n)
  unfold size n at *
  omega

theorem radius9 (n : Nat) (hn : 20 ≤ n) : radiusDebt 9 n (layout n) (Witness.plan n) = 0 :=
  radius9_zero n (size n) (by unfold size; omega)

/-- Even if both plans and radii vary, sublinear payment is possible
exactly when the tested radius is eventually at least nine. -/
theorem radius_threshold (r : Nat → Nat) :
    (∃ p : Nat → Plan, Small (fun n => radiusDebt (r n) n (layout n) (p n))) ↔
      ∃ N, ∀ n, N ≤ n → 9 ≤ r n := by
  constructor
  · rintro ⟨p,small⟩
    obtain ⟨N,H⟩ := small 11
    refine ⟨N+30000,?_⟩
    intro n hn
    apply Classical.byContradiction
    intro h
    have a : 11*radiusDebt (r n) n (layout n) (p n) ≤ n := H n (by omega)
    have b : 2*size n ≤ radiusDebt 8 n (layout n) (p n) + 260 :=
      radius8_lower n _ (by unfold size; omega) (p n)
    have := radius_antitone n (layout n) (p n) (show r n ≤ 8 by omega)
    unfold size at b
    omega
  · rintro ⟨N,H⟩
    refine ⟨Witness.plan,fun c => ⟨N+20,?_⟩⟩
    intro n hn
    have e := radius_antitone n (layout n) (Witness.plan n) (H n (by omega))
    rw [radius9 n (by omega)] at e
    dsimp only
    rw [Nat.eq_zero_of_le_zero e]
    simp

end GuardStrips.Arms.EdgeSwitch
