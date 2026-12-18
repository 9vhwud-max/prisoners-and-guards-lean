import GuardStrips.BandStability

/-!
# Exact signed accounting for arbitrary diagonal words

A failed block need not violate the amortized bound. We charge its
actual positive overrun and retain the opposite slack as a separate
nonnegative quantity. Telescoping costs no information; the coarse
charge 42 per failure and the 20-unit endpoint estimate are optional.
-/
namespace GuardStrips.Band
open Rings
attribute [local irreducible] phi

def potential (u : Trace) (j : Nat) := phi (u j) (u (j+1))

def stepCost (u : Trace) (j : Nat) := potential u j +
    2 * mass (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4))

def allowance (u : Trace) (j : Nat) := 53 + potential u (j+5)

def overTrace (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (stepCost u j - allowance u j) + overTrace u (j+5) k

def underTrace (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (allowance u j - stepCost u j) + underTrace u (j+5) k

theorem trace_balance (u : Trace) (j k : Nat) :
    potential u j + 2*tally u j k + underTrace u j k =
    53*k + potential u (j+5*k) + overTrace u j k := by
  induction k generalizing j with
  | zero => simp [tally,underTrace,overTrace]
  | succ k ih =>
    have recu := ih (j+5)
    rw [show j+5+5*k=j+5*(k+1) by omega] at recu
    rw [tally,underTrace,overTrace,stepCost,allowance]
    omega

theorem over_trace_le (u : Trace) (j k : Nat) : overTrace u j k ≤ 42 * faults u j k := by
  induction k generalizing j with
  | zero => simp [overTrace,faults]
  | succ k ih =>
    have recu := ih (j+5)
    rw [overTrace,faults,stepCost,allowance,potential,potential,show j+5+1=j+6 by omega]
    split
    · rename_i h
      obtain ⟨p,_,ok⟩ := List.any_eq_true.mp h
      have := bellman (of_decide_eq_true ok)
      omega
    · have A := phi_le (u j) (u (j+1))
      have B : mass (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4)) ≤ 45 := by
        unfold mass
        have := nine (u j)
        have := nine (u (j+1))
        have := nine (u (j+2))
        have := nine (u (j+3))
        have := nine (u (j+4))
        omega
      omega

theorem loose_le_under (u : Trace) (j k : Nat) : loose u j k ≤ underTrace u j k := by
  induction k generalizing j with
  | zero => simp [loose,underTrace]
  | succ k ih =>
    have recu := ih (j+5)
    simp only [loose,underTrace,stepCost,allowance,potential,show j+5+1=j+6 by omega]
    split
    · split <;> omega
    · omega

def over (n : Nat) (f : Field) := four n f (fun u => overTrace u 0 (blocks n))
def under (n : Nat) (f : Field) := four n f (fun u => underTrace u 0 (blocks n))
def boundary (n : Nat) (f : Field) (j : Nat) := four n f (fun u => potential u j)

/-- Exact identity with the signed residual in positive and negative parts. -/
theorem seam_balance (n : Nat) (f : Field) :
    boundary n f 0 + 2*seams n f + under n f =
    212*blocks n + boundary n f (5*blocks n) + over n f := by
  have h (e s : Bool) := trace_balance (trace n f e s) 0 (blocks n)
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [boundary,over,under,seams,four,Nat.zero_add] at *
  omega

theorem over_le (n : Nat) (f : Field) : over n f ≤ 42*breaks n f := by
  have h (e s : Bool) := over_trace_le (trace n f e s) 0 (blocks n)
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [over,breaks,four]
  omega

theorem defects_le_under (n : Nat) (f : Field) : defects n f ≤ under n f := by
  have h (e s : Bool) := loose_le_under (trace n f e s) 0 (blocks n)
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [defects,under,four]
  omega

theorem boundary_le (n : Nat) (f : Field) (j : Nat) : boundary n f j ≤ 20 := by
  have h (e s : Bool) : potential (trace n f e s) j ≤ 5 := phi_le _ _
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [boundary,four]
  omega

theorem seam_over (n : Nat) (f : Field) :
    2*seams n f + defects n f ≤ 212*blocks n+20+over n f := by
  have := seam_balance n f
  have := defects_le_under n f
  have := boundary_le n f (5*blocks n)
  omega

end GuardStrips.Band
