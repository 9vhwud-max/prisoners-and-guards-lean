import GuardStrips.RingBase
import GuardStrips.RingStep
import GuardStrips.RingCount

/-!
Bounded loss on ordinary squares: the second assertion of Conjecture 1
in the arXiv version of Ionascu, Pritikin and Wright (math/0608140v1).
The board is an explicit function. Neither the transfer program nor any
native evaluation axiom is used in the proof of this result.
-/
namespace GuardStrips.Rings

theorem safe_all (n : Nat) : ∀ cut x y, x < n → y < n → safe cut n x y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cut x y hx hy
    by_cases small : n < 34
    · exact safe_below cut small hx hy
    · exact reduce_safe (by omega) cut hx hy ih

theorem square_legal (n : Nat) : legal n (paint true n) := by
  intro x y hx hy
  have centre : window (paint true n) n x y 1 1 = paint true n x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  have p := safe_all n true x y hx hy
  unfold safe test at p
  rw [centre] at p
  exact p

/-- For every side n there is a legal half-dependent placement with
at least (3n² - 12)/5 prisoners. Integer form avoids rounded subtraction. -/
theorem bounded_deficit (n : Nat) :
    ∃ f : Field, legal n f ∧ 3 * n^2 ≤ 5 * total n f + 12 :=
  ⟨paint true n, square_legal n, square_count n⟩

end GuardStrips.Rings
