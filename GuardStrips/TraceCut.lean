import GuardStrips.TraceSquare
import GuardStrips.RigidCutSmall

/-! # The unrestricted square bound pays for every active Hall cut

Apply the trace inequality to the actual board obtained by pruning to
the selected requests and their *active* neighbours. The exact reference
population cancels the quadratic term before division by 39520.
-/
namespace GuardStrips.SquareHall.RigidCut.TraceCut
open Rings Hall Wing Normal
set_option maxHeartbeats 1300000
variable {n : Nat} {f : Field} {Q : Point → Prop}

/-- Keep the exact residue correction in the integer budget. -/
def budget (n : Nat) : Nat :=
  (7901*n + 15934 + 7904*Corner.adjustment (n%20)) / 39520

theorem budget_le (n : Nat) : budget n ≤ (7901*n + 284670) / 39520 := by
  have := Corner.adjustment_le n
  unfold budget
  omega

theorem tally {xs ys : List Point} (hx : xs.Nodup) (hy : ys.Nodup)
    (m : ∀ p, p ∈ xs ↔ p ∈ ys ∧ Q p) : xs.length = count ys Q :=
  Nat.le_antisymm
    (hx.length_le_of_subset (fun _ h => mem_select.mpr ((m _).mp h)))
    ((select_nodup hy _).length_le_of_subset (fun _ h => (m _).mpr (mem_select.mp h)))

theorem cut (hn : 20 ≤ n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) +
      budget n := by
  let g := prune n f Q
  have hg : legal n g := prune_ok hn ok Q
  have a : (plus n g).length = count (requests n f) Q :=
    tally (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _) (fun _ => prune_plus)
  have b : (minus n g).length = count (minus n f) (near (requests n f) (Active n f) Q) :=
    tally (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => prune_minus)
  have bal : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance hg (BandRepair.repaired_legal n hn)
  have ref : 3*n^2+n = 5*total n (reference n) + Corner.adjustment (n%20) :=
    BandRepair.repaired_count n hn
  have top := Pressure.Trace.legal_upper (by omega) hg
  unfold budget
  omega

theorem active_defect (hn : 20 ≤ n) (ok : legal n f) :
    defect (requests n f) (minus n f) (Active n f) ≤ budget n :=
  defect_le_iff.mpr (cut hn ok)

theorem debt_le_active (n : Nat) (f : Field) :
    Bridge.debt n f ≤ defect (requests n f) (minus n f) (Active n f) := by
  apply defect_le_iff.mpr
  intro Q
  have a : Condition (requests n f) (minus n f) (Active n f)
      (defect (requests n f) (minus n f) (Active n f)) := defect_le_iff.mp (Nat.le_refl _)
  refine Nat.le_trans (a Q) (Nat.add_le_add_right (count_mono ?_) _)
  rintro q _ ⟨p,m,t,e⟩
  exact ⟨p,m,t,active_close e⟩

theorem debt (hn : 20 ≤ n) (ok : legal n f) : Bridge.debt n f ≤ budget n :=
  Nat.le_trans (debt_le_active n f) (active_defect hn ok)

theorem matching (hn : 20 ≤ n) (ok : legal n f) :
    Nonempty (Matching (requests n f) (minus n f) (Active n f) (budget n)) :=
  hall (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) (cut hn ok)

theorem subset_matching (hn : 20 ≤ n) (ok : legal n f) (Q : Point → Prop) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) (budget n)) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select]
  refine Nat.le_trans (cut hn ok _) (Nat.add_le_add_right (count_mono ?_) _)
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

end GuardStrips.SquareHall.RigidCut.TraceCut
