import GuardStrips.Band
import GuardStrips.Corner

/-! A bound on actual coordinate boards. A violation and the uncovered
population are computed from the given board; neither is an assumption.
The bound is most informative when a competitor resembles the striped
arms but may have completely different diagonal words. -/
namespace GuardStrips.Band
open Rings

abbrev Trace := Nat → M

def blockOK (u : Trace) (j : Nat) : Bool :=
  (List.finRange 4).any fun p => decide
    (Fits p (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4)) (u (j+5)) (u (j+6)))

def tally (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4)) + tally u (j+5) k

def faults (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if blockOK u j then faults u (j+5) k else faults u (j+5) k + 1

theorem nine (a : M) : pop a ≤ 9 :=
  Nat.le_trans List.countP_le_length (by simp)

theorem extract (u : Trace) (j k : Nat) :
    Chain k (u j) (u (j+1)) (tally u j k) (faults u j k) := by
  induction k generalizing j with
  | zero => exact .nil _ _
  | succ k ih =>
    rw [tally, faults]
    split
    · rename_i h
      obtain ⟨p,_,ok⟩ := List.any_eq_true.mp h
      exact .step (of_decide_eq_true ok) (ih (j+5))
    · exact .skip (by
        unfold mass
        have := nine (u j)
        have := nine (u (j+1))
        have := nine (u (j+2))
        have := nine (u (j+3))
        have := nine (u (j+4))
        omega) (ih (j+5))

theorem trace_bound (u : Trace) (k : Nat) :
    2 * tally u 0 k ≤ 53*k + 5 + 42 * faults u 0 k :=
  track_bound ⟨_,_,extract u 0 k⟩

/-- Row and column distances are measured inwards from each corner. -/
def view (n : Nat) (f : Field) (east south : Bool) (j i : Nat) : Nat :=
  let x := j + (i-4)
  let y := j + (4-i)
  f (if east then n-1-x else x) (if south then n-1-y else y)

def trace (n : Nat) (f : Field) (east south : Bool) : Trace := fun j =>
  let bits := (List.range 9).map fun i => decide (view n f east south j i = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

theorem trace_bit (n : Nat) (f : Field) (e s : Bool) (j i : Nat) (hi : i < 9) :
    (trace n f e s j).val.testBit i = decide (view n f e s j i = 1) := by
  change (BitVec.ofBoolListLE
    ((List.range 9).map fun k => decide (view n f e s j k = 1))).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hi]

def four (n : Nat) (f : Field) (g : Trace → Nat) : Nat :=
  g (trace n f false false) + g (trace n f true false) +
  g (trace n f false true) + g (trace n f true true)

def blocks (n : Nat) := (n-20)/10
def coreSide (n : Nat) := 20+(n-20)%10

theorem split_side (n : Nat) (hn : 20 ≤ n) : n = coreSide n + 10*blocks n := by
  unfold coreSide blocks
  omega

def seams (n : Nat) (f : Field) : Nat := four n f (fun u => tally u 0 (blocks n))
def breaks (n : Nat) (f : Field) : Nat := four n f (fun u => faults u 0 (blocks n))

/-- Residual population beyond the four measured seam tracks, the
straight-arm allowance and a completely filled central square. -/
def excess (n : Nat) (f : Field) : Nat :=
  total n f - (seams n f + arms (coreSide n) (blocks n) + (coreSide n)^2)

theorem cover_board (n : Nat) (hn : 20 ≤ n) (f : Field) :
    Covered n (total n f - excess n f) (breaks n f) := by
  have T (e s : Bool) : Track (blocks n) (tally (trace n f e s) 0 (blocks n))
      (faults (trace n f e s) 0 (blocks n)) := ⟨_,_,extract _ _ _⟩
  refine ⟨coreSide n,blocks n,_,_,_,_,_,_,_,_,by unfold coreSide; omega,
    by unfold coreSide; omega,split_side n hn,T false false,T true false,
    T false true,T true true,rfl,?_⟩
  simp only [excess,seams,four]
  omega

/-- A deterministic rigidity alternative, with no template assumption. -/
theorem board_bound (n : Nat) (hn : 20 ≤ n) (f : Field) :
    5*total n f ≤ 3*n^2+n+1703+105*breaks n f+5*excess n f := by
  have := surface_bound (cover_board n hn f)
  omega

theorem optimal_escape (n : Nat) (hn : 20 ≤ n) (f : Field)
    (optimal : total n f = Digits.square n) {d : Nat}
    (high : 3*n^2+n+1703+d ≤ 5*Digits.square n) :
    d ≤ 105*breaks n f + 5*excess n f := by
  have := board_bound n hn f
  omega

end GuardStrips.Band
