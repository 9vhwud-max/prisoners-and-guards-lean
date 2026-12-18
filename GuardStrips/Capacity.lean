import GuardStrips.Digits
import GuardStrips.Coordinates
import GuardStrips.DiagonalLegal
import GuardStrips.DiagonalCount

/-!
# Exact square capacity on coordinate boards

The expression in `Digits.square` uses only nonnegative integer arithmetic
and the local mask test, not a maximization over fields. Both directions of
the coordinate/strip correspondence are needed for equality.
-/
namespace GuardStrips.Rings

theorem exact_square (n : Nat) (hn : 1 ≤ n) :
    (∀ f, legal n f → total n f ≤ Digits.square n) ∧
    ∃ f, legal n f ∧ total n f = Digits.square n := by
  by_cases h : n = 1
  · subst n
    have one (f : Field) : total 1 f = f 0 0 := by
      simp [total, show List.range 1 = [0] by rfl]
    have eq : Digits.square 1 = 1 := rfl
    rw [eq]
    constructor
    · intro f ok
      rw [one]
      rcases ok 0 0 (by decide) (by decide) with z | ⟨o, _⟩ <;> omega
    · refine ⟨fun _ _ => 1, ?_, one _⟩
      intro x y hx hy
      have : x = 0 := by omega
      have : y = 0 := by omega
      subst x y
      exact Or.inr ⟨rfl, by decide⟩
  obtain ⟨_, upper, b, ok, eq, _⟩ := Digits.square_formula n (by omega)
  constructor
  · intro f hf
    obtain ⟨a, ha, score_eq⟩ := legal_to_valid hf
    rw [← score_eq]
    exact upper a ha
  · obtain ⟨f, hf, count_eq⟩ := valid_to_legal ok
    exact ⟨f, hf, count_eq.trans eq⟩

/-- A linear, not just constant, guaranteed surplus over three fifths. -/
theorem linear_surplus (n : Nat) (hn : 20 ≤ n) :
    3*n^2 + n ≤ 5 * Digits.square n + 44 := by
  have lo := Diagonal.painted_lower hn
  have hi := (exact_square n (by omega)).1 _ (Diagonal.square_legal n hn)
  omega

end GuardStrips.Rings
