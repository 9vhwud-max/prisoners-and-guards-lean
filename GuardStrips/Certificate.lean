import GuardStrips.Transfer

namespace GuardStrips

abbrev Prediction := Nat → Nat × Bool

variable {h : Nat}

/-- Test the terminal values on a finite interval, reusing adjacent layers. -/
def tests (t : Moves h) (f : Prediction) (k : Nat) (v : Layer h) : Nat → Bool
  | 0 => true
  | r+1 => decide (finish v = some (f (k+2))) && tests t f (k+1) (step t v) r

/-- a is the *width* of the earlier layer. -/
def certificate (h a p d : Nat) (f : Prediction) : Bool :=
  let t := moves h
  let j := a - 2
  decide (run t (j+p) = raiseAll d (run t j)) &&
    tests t f 0 (initial h) (j+p)

theorem tests_sound {f : Prediction} {k r i : Nat}
    (ok : tests (moves h) f k (layer h k) r = true) (lo : k ≤ i) (hi : i < k+r) :
    finish (layer h i) = some (f (i+2)) := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [tests, Bool.and_eq_true, decide_eq_true_eq, ← layer_succ] at ok
    by_cases e : i = k
    · subst i; exact ok.1
    · exact ih ok.2 (by omega) (by omega)

/-- Derive the unrestricted theorem. Finite evaluation is confined to
`certificate`; the transfer invariant, induction and extrapolation are proofs. -/
theorem certified {a p d : Nat} {f : Prediction} (ha : 2 ≤ a) (hp : 0 < p)
    (cert : certificate h a p d f = true)
    (period : ∀ n, a ≤ n → some (f (n+p)) = shift d (some (f n)))
    (n : Nat) (hn : 2 ≤ n) : Result h n (f n).1 (f n).2 := by
  unfold certificate at cert
  rw [Bool.and_eq_true, decide_eq_true_eq] at cert
  have rep : layer h (a-2+p) = raiseAll d (layer h (a-2)) := cert.1
  have base : tests (moves h) f 0 (layer h 0) (a-2+p) = true := cert.2
  have complete (k : Nat) : finish (layer h k) = some (f (k+2)) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k < a-2+p
      · exact tests_sound base (by omega) (by omega)
      · have link := propagate rep (k := k-p) (by omega)
        rw [show k-p+p = k by omega] at link
        rw [link, finish_shift, ih (k-p) (by omega), ← period _ (by omega),
            show k-p+2+p = k+2 by omega]
  have result := finish_spec h (n-2)
  rw [complete, show n-2+2 = n by omega] at result
  exact result

end GuardStrips
