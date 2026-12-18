import GuardStrips.FoldExample
import GuardStrips.FoldFive

/-! # The five-site obstruction is attained on an ordinary board

One request sees the centre (17,15) in the source. Four more requests
see the corresponding centre one period later. The fold puts all five
around the same occupied centre. Every one-point omission passes the
entire lifted test; monotonicity deals with all smaller retentions.
The original board is matched, not a counterexample to regular Hall.
-/
namespace GuardStrips.SquareHall.Fold.Sharp
open Rings Hall RigidCut RigidCut.FoldExample
set_option maxHeartbeats 1600000

def five : Example :=
  ⟨[(18,14),(26,24),(27,24),(26,26),(28,26)],
   [(18,13),(19,15),(26,23),(27,23),(26,25),(28,25),(25,26),(27,26)],
   (17,15), (18,14), (18,14), (26,24)⟩

private theorem checked : verify five = true ∧
    five.A.all (fun p => checkLift (keep five [p]) five.D) = true ∧
    matchTest five [(18,13),(26,23),(27,23),(26,25),(28,25)] = true ∧
    (five.A.filter readMark).length = 5 ∧
    (five.D.filter (repeated five.D)).length = 0 := by native_decide

theorem original : Source five := source checked.1

theorem result : RigidCut.FoldExample.Result five 5 8 5 0 := by
  have k : ∃ p ∈ five.A, Fold.sees five.centre p :=
    ⟨(18,14),by decide,by unfold Fold.sees;decide⟩
  exact ⟨original,original.matched checked.2.2.1,by rw [original.req];rfl,
    original.neighbours,original.marks.trans checked.2.2.2.1,
    original.credit.trans checked.2.2.2.2,original.uniq,
    fun _ => original.necessary k,original.restore⟩

theorem proper {s : Point → Prop} (miss : ∃ a ∈ five.A, ¬s a) :
    Feasible 120 (board five) s := by
  obtain ⟨a,m,u⟩ := miss
  have v : Safe (keep five [a]) five.D :=
    safe_of_check (List.all_eq_true.mp checked.2.1 a m)
  have safe : Admissible 120 (board five) (fun p => p≠a) := by
    intro p mp _ z near
    have reg := original.nw p (List.mem_append.mpr (.inl mp))
    unfold NW at reg
    unfold Fold.sees at near
    rw [original.agree [a] (fun _ _ => by simp)]
    exact v _ _ (by omega) (by omega)
  exact ⟨original.uniq s,thin safe (fun _ _ t e => u (e ▸ t))⟩

theorem exact_test (s : Point → Prop) :
    Feasible 120 (board five) s ↔ ∃ a ∈ five.A, ¬s a := by
  refine ⟨fun h => ?_,proper⟩
  obtain ⟨p,m,u⟩ := count_pos.mp (result.mandatory s h.2)
  exact ⟨p,original.add ▸ m,u⟩

theorem full_block : Block 120 (board five) five.A := by
  refine ⟨by decide,by rw [original.add]; exact fun _ h => h,?_⟩
  intro h
  obtain ⟨_,m,u⟩ := (exact_test _).mp h
  exact u m

theorem no_shorter {xs : List Point} (h : Block 120 (board five) xs) : 5 ≤ xs.length := by
  have inc : five.A ⊆ xs := by
    intro a m
    exact Classical.byContradiction (fun u => h.2.2 (proper ⟨a,m,u⟩))
  have nd : five.A.Nodup := by decide
  exact nd.length_le_of_subset inc

/-- In particular no choice of witnesses of size at most four suffices,
even with unique phases, NW support, and a legal source. -/
theorem sharp :
    legal 120 (board five) ∧
    (∀ p ∈ changeSet 120 (board five) (reference 120), NW 120 p) ∧
    Unique 120 (board five) (fun _ => True) ∧
    ¬Feasible 120 (board five) (fun _ => True) ∧
    ∀ xs, Block 120 (board five) xs → 5 ≤ xs.length := by
  refine ⟨original.legal,original.nw,original.uniq _,?_,fun _ h => no_shorter h⟩
  intro h
  obtain ⟨_,_,u⟩ := (exact_test _).mp h
  exact u trivial

end GuardStrips.SquareHall.Fold.Sharp
