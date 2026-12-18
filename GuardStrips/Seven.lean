import GuardStrips.Certificate

/-!
Seven rows. The two layers for the period test and the finite sequence of
terminal checks are computed in a single pass through widths 2 to 24.
-/

namespace GuardStrips

variable {h : Nat}

/-- Check the next r finishes and return the layer immediately after them. -/
def scan (t : Moves h) (f : Prediction) (k : Nat) (v : Layer h) : Nat → Layer h × Bool
  | 0 => (v, true)
  | r+1 =>
    let ok := decide (finish v = some (f (k+2)))
    let tail := scan t f (k+1) (step t v) r
    (tail.1, ok && tail.2)

theorem scan_eq (t : Moves h) (f : Prediction) (k r : Nat) :
    scan t f k (run t k) r = (run t (k+r), tests t f k (run t k) r) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    have next : step t (run t k) = run t (k+1) := rfl
    rw [scan, tests, next, ih, show k+1+r = k+(r+1) by omega]

theorem tests_split (t : Moves h) (f : Prediction) (k r p : Nat) :
    tests t f k (run t k) (r+p) =
      (tests t f k (run t k) r && tests t f (k+r) (run t (k+r)) p) := by
  induction r generalizing k with
  | zero => simp [tests]
  | succ r ih =>
    have next : step t (run t k) = run t (k+1) := rfl
    rw [Nat.succ_add, tests, tests, next, ih, show k+1+r = k+(r+1) by omega, Bool.and_assoc]

/-- Compute each layer once, retaining the first layer of the period. -/
def singlePass (h a p d : Nat) (f : Prediction) : Bool :=
  let t := moves h
  let j := a-2
  let first := scan t f 0 (run t 0) j
  let last := scan t f j first.1 p
  decide (last.1 = raiseAll d first.1) && (first.2 && last.2)

theorem singlePass_eq (h a p d : Nat) (f : Prediction) :
    singlePass h a p d f = certificate h a p d f := by
  simp only [singlePass, certificate, scan_eq, Nat.zero_add]
  have split := tests_split (moves h) f 0 (a-2) p
  simp only [Nat.zero_add] at split
  rw [← split]
  rfl

def seven (n : Nat) : Nat × Bool :=
  (if n < 15 then
    [0, 0, 8, 14, 16, 21, 25, 28, 34, 38, 41, 46, 49, 54, 58][n]?.getD 0
   else (25*n - 3) / 6,
   decide (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 9))

theorem check7 : certificate 7 18 6 25 seven = true := by
  rw [← singlePass_eq]
  native_decide

theorem height7 (n : Nat) (hn : 2 ≤ n) : Result 7 n (seven n).1 (seven n).2 := by
  apply certified (by decide) (by decide) check7 _ n hn
  intro k hk
  have tail (m : Nat) (hm : 15 ≤ m) : seven m = ((25*m-3)/6, false) := by
    unfold seven
    rw [ite_eq_right (by omega), decide_eq_false (by omega)]
  rw [tail _ (by omega), tail _ (by omega)]
  simp only [shift, Option.some.injEq, Prod.mk.injEq]
  exact ⟨by omega, trivial⟩

/-- Beyond the short exceptional widths there is never a unique optimum. -/
theorem rectangle_seven (n : Nat) (hn : 15 ≤ n) :
    Result 7 n ((25*n-3)/6) false := by
  have e : seven n = ((25*n-3)/6, false) := by
    unfold seven
    rw [ite_eq_right (by omega), decide_eq_false (by omega)]
  simpa only [e] using height7 n (by omega)

end GuardStrips
