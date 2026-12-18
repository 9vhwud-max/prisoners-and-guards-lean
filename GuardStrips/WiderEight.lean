import GuardStrips.WiderCore

namespace GuardStrips

theorem check8 : certificate 8 11 2 10 eight = true := by
  rw [← Wider.check_eq]
  native_decide

theorem height8 (n : Nat) (hn : 2 ≤ n) : Result 8 n (eight n).1 (eight n).2 := by
  apply certified (by decide) (by decide) check8 _ n hn
  intro k hk
  have tail (m : Nat) (hm : 4 ≤ m) : eight m = (5*m-1, false) := by
    simp [eight, show m ≠ 3 by omega]
  rw [tail _ (by omega), tail _ (by omega)]
  simp [shift]
  omega

/-- Eight rows admit at least two optimal configurations for every width ≥ 4. -/
theorem rectangle_eight (n : Nat) (hn : 4 ≤ n) :
    Result 8 n (5*n-1) false := by
  simpa [eight, show n ≠ 3 by omega] using height8 n (by omega)

end GuardStrips
