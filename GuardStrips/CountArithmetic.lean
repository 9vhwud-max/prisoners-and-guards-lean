import GuardStrips.Exact

/-! Arithmetic of the three residue classes of the six-row census. -/
namespace GuardStrips.Exact

theorem count_multiple (k : Nat) : count (3*k) = 2^k := by
  simp [count, show (3*k) / 3 = k by omega, show (3*k) % 3 = 0 by omega]

theorem count_one (k : Nat) :
    count (3*k+1) = 2^(k-2) * (9*k^2 + 31*k + 32) := by
  simp [count, show (3*k+1) / 3 = k by omega, show (3*k+1) % 3 = 1 by omega]

theorem count_two (k : Nat) : count (3*k+2) = 2^k * (3*k + 4) := by
  simp [count, show (3*k+2) / 3 = k by omega, show (3*k+2) % 3 = 2 by omega]

/-- The third difference vanishes after removing the geometric factor.
The additive form needs no subtraction of counts. -/
theorem count_recurrence (n : Nat) (hn : 9 ≤ n) :
    count (n+9) + 12 * count (n+3) = 6 * count (n+6) + 8 * count n := by
  let k := n / 3
  let r := n % 3
  rw [show n + 9 = 3 * (k+3) + r by omega,
      show n + 6 = 3 * (k+2) + r by omega,
      show n + 3 = 3 * (k+1) + r by omega,
      show n = 3*k + r by omega]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with h | h | h
  · simp only [h, Nat.add_zero, count_multiple, Nat.pow_succ]
    grind
  · simp only [h, count_one, show k+3-2 = k-2+3 by omega,
      show k+2-2 = k-2+2 by omega, show k+1-2 = k-2+1 by omega, Nat.pow_succ]
    grind
  · simp only [h, count_two, Nat.pow_succ]
    grind

end GuardStrips.Exact
