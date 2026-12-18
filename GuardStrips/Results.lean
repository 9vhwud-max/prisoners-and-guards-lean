import GuardStrips.Certificate

/-! Exact values and uniqueness for every width n ≥ 2.
The short boards n < h are included so that no transposition lemma is needed. -/
namespace GuardStrips

def one (n : Nat) : Nat × Bool :=
  (2*n / 3, decide (n % 3 = 0))

def two (n : Nat) : Nat × Bool :=
  (if n = 2 ∨ n = 4 then n else n+1, decide (n = 3 ∨ n = 5 ∨ n = 7))

def three (n : Nat) : Nat × Bool := (2*n, decide (n ≠ 3))

def four (n : Nat) : Nat × Bool :=
  ((9*n + 4) / 4 + (if n % 8 = 3 then 1 else 0) -
    (if n = 2 ∨ n = 4 ∨ n = 12 then 1 else 0), decide (n = 3 ∨ n = 5))

def five (n : Nat) : Nat × Bool :=
  (3*n + (if n = 3 then 1 else 0), decide (n ≤ 4 ∨ n = 7 ∨ n = 10 ∨ n ≥ 12))

def six (n : Nat) : Nat × Bool :=
  (11*n / 3 + (if n = 3 then 1 else 0), decide (n = 3))

-- Only these six finite computations use the Lean compiler as an oracle.
theorem check1 : certificate 1 4 3 2 one = true := by native_decide
theorem check2 : certificate 2 10 1 1 two = true := by native_decide
theorem check3 : certificate 3 8 1 2 three = true := by native_decide
theorem check4 : certificate 4 19 8 18 four = true := by native_decide
theorem check5 : certificate 5 16 1 3 five = true := by native_decide
theorem check6 : certificate 6 10 3 11 six = true := by native_decide

theorem height1 (n : Nat) (hn : 2 ≤ n) : Result 1 n (one n).1 (one n).2 := by
  apply certified (by decide) (by decide) check1 _ n hn
  intro k hk
  simp [one, shift]
  omega

theorem height2 (n : Nat) (hn : 2 ≤ n) : Result 2 n (two n).1 (two n).2 := by
  apply certified (by decide) (by decide) check2 _ n hn
  intro k hk
  have hu : ∀ j : Nat, 10 ≤ j → two j = (j + 1, false) := by
    intro j hj
    unfold two
    rw [ite_eq_right (by omega), decide_eq_false (by omega)]
  rw [hu _ (by omega), hu _ hk]
  rfl

theorem height3 (n : Nat) (hn : 2 ≤ n) : Result 3 n (three n).1 (three n).2 := by
  apply certified (by decide) (by decide) check3 _ n hn
  intro k hk
  simp [three, shift]
  omega

theorem height4 (n : Nat) (hn : 2 ≤ n) : Result 4 n (four n).1 (four n).2 := by
  apply certified (by decide) (by decide) check4 _ n hn
  intro k hk
  simp [four, shift]
  repeat' first | omega | split

theorem height5 (n : Nat) (hn : 2 ≤ n) : Result 5 n (five n).1 (five n).2 := by
  apply certified (by decide) (by decide) check5 _ n hn
  intro k hk
  have hu : ∀ j : Nat, 16 ≤ j → five j = (3*j, true) := by
    intro j hj
    unfold five
    rw [ite_eq_right (by omega), decide_eq_true (by omega)]
    rfl
  rw [hu _ (by omega), hu _ hk]
  simp [shift, Nat.mul_add]

theorem height6 (n : Nat) (hn : 2 ≤ n) : Result 6 n (six n).1 (six n).2 := by
  apply certified (by decide) (by decide) check6 _ n hn
  intro k hk
  simp [six, shift]
  repeat' first | omega | split

/-- The four-row maximum, with the two exceptions in the range n ≥ 4. -/
theorem rectangle_four (n : Nat) (hn : 4 ≤ n) :
    Result 4 n ((9*n+4)/4 + (if n%8 = 3 then 1 else 0) -
      (if n = 4 ∨ n = 12 then 1 else 0)) (decide (n = 5)) := by
  simpa [four, show n ≠ 2 by omega, show n ≠ 3 by omega] using height4 n (by omega)

/-- The six-row bound is tight, and there is always more than one optimum. -/
theorem rectangle_six (n : Nat) (hn : 4 ≤ n) :
    Result 6 n (11*n / 3) false := by
  simpa [six, show n ≠ 3 by omega] using height6 n (by omega)

end GuardStrips
