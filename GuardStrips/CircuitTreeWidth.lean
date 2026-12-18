import GuardStrips.CircuitTreeBoard

/-! # Thin fronts give tied edits

On a tree rooted at an earlier translate, either a small prefix
ties the template or enough distinct requests occupy successive
generations. A bound on the size of forbidden ties converts to
a population bound without any assumption about the whole cut. -/
namespace GuardStrips.Hall.CircuitTree
open Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {r x : α}
variable (T : CircuitTree xs ys R r)

theorem level {k : Nat} (m : x ∈ xs) (le : k ≤ T.depth x) :
    ∃ i ∈ xs, T.depth i = k := by
  generalize e : T.depth x = j at le
  induction j generalizing x with
  | zero => exact ⟨r,T.root,T.start.trans (by omega)⟩
  | succ j ih =>
    by_cases h : k = j+1
    · exact ⟨x,m,e.trans h.symm⟩
    have n : x ≠ r := fun u => by rw [u,T.start] at e; omega
    obtain ⟨a,_,b⟩ := T.branch x m n
    exact ih a (by omega) (by omega)

theorem width {k : Nat} (m : x ∈ xs) (le : k ≤ T.depth x) :
    2*k+1 ≤ count xs (T.ball k) ∨
    ∃ d < k, count xs (T.ball d) ≤ 2*d+1 ∧ count xs (fun i => T.depth i = d+1) = 1 := by
  induction k with
  | zero =>
    exact .inl (count_pos.mpr ⟨r,T.root,by unfold ball;rw [T.start];omega⟩)
  | succ j ih =>
    rcases ih (by omega) with w|⟨i,h,u,v⟩
    · have more : 0 < count xs (fun i => T.depth i = j+1) := count_pos.mpr (T.level m le)
      have := (T.ball_count j).trans (T.frontier j)
      by_cases yes : 2*(j+1)+1 ≤ count xs (T.ball (j+1))
      · exact .inl yes
      exact .inr ⟨j,by omega,by omega,by omega⟩
    exact .inr ⟨i,by omega,u,v⟩

end GuardStrips.Hall.CircuitTree

namespace GuardStrips.SquareHall.RigidCut.TreeBoard
open Rings Hall Wing
variable {n t : Nat} {f : Field} {p q : Point}

theorem clash_or_tie (c : Canonical n f)
    (T : CircuitTree (plus n f) (minus n f) (Active n f) p)
    (mq : q ∈ plus n f) (clash : close q (p.1+10*t,p.2+10*t)) :
    6*t+1 ≤ count (plus n f) (T.ball (3*t)) ∨
    ∃ d < 3*t, count (plus n f) (T.ball d) ≤ 2*d+1 ∧
      count (plus n f) (fun i => T.depth i = d+1) = 1 ∧
      ¬T.ball d q ∧ T.ball d p ∧
      legal n (prefixEdit n f (Active n f) (T.ball d)) ∧
      total n (prefixEdit n f (Active n f) (T.ball d)) = total n (reference n) := by
  have a := (clash_depth T c.support mq clash).1
  rcases T.width mq a with h|⟨d,lt,w,e⟩
  · left;omega
  have h := Frost.active_safe c.large c.ok
  have := prefix_loss h c.large T d
  exact .inr ⟨d,lt,w,e,by unfold CircuitTree.ball;omega,
    by unfold CircuitTree.ball;rw [T.start];omega,prefix_legal h _,by omega⟩

end GuardStrips.SquareHall.RigidCut.TreeBoard
