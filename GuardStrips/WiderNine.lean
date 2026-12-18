import GuardStrips.WiderCore

namespace GuardStrips

theorem check9 : certificate 9 15 2 11 nine = true := by
  rw [← Wider.check_eq]
  native_decide

theorem height9 (n : Nat) (hn : 2 ≤ n) : Result 9 n (nine n).1 (nine n).2 := by
  apply certified (by decide) (by decide) check9 _ n hn
  intro k hk
  have tail (m : Nat) (hm : 11 ≤ m) : nine m = ((11*m-1)/2, decide (m%2 = 1)) := by
    simp [nine, hm, show m ≠ 3 by omega, show m ≠ 7 by omega, show ¬ m < 9 by omega]
  rw [tail _ (by omega), tail _ (by omega)]
  simp only [shift,Option.some.injEq,Prod.mk.injEq]
  rw [show (k+2)%2 = k%2 by omega]
  exact ⟨by omega,rfl⟩

/-- At nine rows and width at least nine, the optimum is unique precisely
at odd widths starting with eleven (not at width nine). -/
theorem rectangle_nine (n : Nat) (hn : 9 ≤ n) :
    Result 9 n ((11*n-1)/2) (decide (11 ≤ n ∧ n%2 = 1)) := by
  simpa [nine,show ¬ n < 9 by omega, show n ≠ 3 by omega, show n ≠ 7 by omega]
    using height9 n (by omega)

end GuardStrips
