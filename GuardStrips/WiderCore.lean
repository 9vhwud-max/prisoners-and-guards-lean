import GuardStrips.Seven
import GuardStrips.WiderStep

/-! A bit-parallel implementation of the ordinary single-pass certificate. -/
namespace GuardStrips.Wider
variable {h : Nat}

structure Cache (h : Nat) where
  triples : Grid h Nat
  right : Vector Nat (2^h)
  populations : Vector Nat (2^h)

def cache (h : Nat) : Cache h := ⟨gates h, edges h, weights h⟩

def sweep (c : Cache h) (f : Prediction) (k : Nat) (v : Layer h) :
    Nat → Layer h × Bool
  | 0 => (v, true)
  | r+1 =>
    let q := rowsOf v
    let ok := decide (close (h := h) c.right q = some (f (k+2)))
    let tail := sweep c f (k+1) (advance c.triples c.populations q) r
    (tail.1, ok && tail.2)

theorem sweep_eq (f : Prediction) (k : Nat) (v : Layer h) (r : Nat) :
    sweep (cache h) f k v r = scan (moves h) f k v r := by
  induction r generalizing k v with
  | zero => rfl
  | succ r ih =>
    rw [sweep,scan]
    simp only [cache,advance_eq,close_eq] at *
    rw [ih]

def check (h a p d : Nat) (f : Prediction) : Bool :=
  let c := cache h
  let j := a-2
  let first := sweep c f 0 (initial h) j
  let last := sweep c f j first.1 p
  decide (last.1 = raiseAll d first.1) && (first.2 && last.2)

theorem check_eq (h a p d : Nat) (f : Prediction) :
    check h a p d f = certificate h a p d f := by
  rw [← singlePass_eq]
  simp only [check,singlePass,sweep_eq]
  rfl

end GuardStrips.Wider

namespace GuardStrips

def eight (n : Nat) : Nat × Bool :=
  (if n = 3 then 16 else 5*n-1, decide (n = 3))

def nine (n : Nat) : Nat × Bool :=
  (if n < 9 then [0,0,10,18,21,27,33,38,44][n]?.getD 0 else (11*n-1)/2,
   decide (n = 3 ∨ n = 7 ∨ (11 ≤ n ∧ n%2 = 1)))

end GuardStrips
