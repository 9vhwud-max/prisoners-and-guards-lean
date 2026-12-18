import GuardStrips.CircuitTwin
import GuardStrips.CircuitSuperSharp

/-! # Radius two is necessary, independently of the endpoint tie rule

The minimum antidiagonal contains only the expensive deletion.
Every other deletion is at Chebyshev distance exactly two. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.FirstSharp
open Rings Hall
set_option maxHeartbeats 1000000

theorem unique_front (left : Bool) (q : Point) :
    Twin.First left 120 board q ↔ q=(23,20) := by
  rw [Twin.First,source.2.2.1]
  constructor
  · intro h
    have low := h.2 (23,20) (by decide)
    have strict : ∀ p ∈ H, p=(23,20) ∨ 43 < p.1+p.2 := by decide
    exact (strict q h.1).resolve_right (fun lt => low (.inl lt))
  intro eq
  subst q
  cases left <;> decide

theorem radius_sharp (left : Bool) (q : Point) (first : Twin.First left 120 board q) :
    (∀ p ∈ minus 120 board, sees q p →
      ∀ D, legal 120 (undo 120 board D (fun y => y=p)) → 3 ≤ count (plus 120 board) D) ∧
    ∃ p ∈ minus 120 board, close q p ∧ ¬sees q p ∧
      ∃ D, count (plus 120 board) D ≤ 2 ∧ legal 120 (undo 120 board D (fun y => y=p)) := by
  rw [(unique_front left q).mp first]
  have only : ∀ p ∈ minus 120 board, sees (23,20) p → p=(23,20) := by
    rw [source.2.2.1]
    unfold sees
    decide
  refine ⟨?_,?_⟩
  · intro p m s D
    rw [only p m s]
    exact lower
  obtain ⟨b,t,a,_,p,m,c,D,d,v⟩ := Twin.two_near (by decide) source.1
    (by rw [source.2.2.1];decide)
  rw [(unique_front b t).mp a] at c
  refine ⟨p,m,c,?_,D,d,v⟩
  intro s
  rw [only p m s] at v
  have := lower v
  omega

end GuardStrips.SquareHall.RigidCut.Cost.FirstSharp
