import GuardStrips.BandGeometry

/-! Rigidity beyond an upper bound. Count the locally compatible steps
that *fail* to saturate the very same Bellman potential. The result
applies to the actual four traces of a given square board. -/
namespace GuardStrips.Band
open Rings

attribute [local irreducible] phi
def loose (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let cost := phi (u j) (u (j+1)) +
        2 * mass (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4))
    let limit := 53 + phi (u (j+5)) (u (j+6))
    if blockOK u j then
      (if cost < limit then 1 else 0) + loose u (j+5) k
    else loose u (j+5) k

theorem stability (u : Trace) (j k : Nat) :
    phi (u j) (u (j+1)) + 2*tally u j k + loose u j k ≤ 53*k+5+42*faults u j k := by
  induction k generalizing j with
  | zero => simpa [tally,loose,faults] using phi_le (u j) (u (j+1))
  | succ k ih =>
    have recu := ih (j+5)
    rw [show j+5+1=j+6 by omega] at recu
    simp only [tally,faults,loose]
    split
    · rename_i h
      obtain ⟨p,_,ok⟩ := List.any_eq_true.mp h
      have := bellman (of_decide_eq_true ok)
      split <;> omega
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

def defects (n : Nat) (f : Field) := four n f (fun u => loose u 0 (blocks n))

theorem seam_stability (n : Nat) (f : Field) :
    2*seams n f + defects n f ≤ 212*blocks n+20+42*breaks n f := by
  have h (e s : Bool) := stability (trace n f e s) 0 (blocks n)
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [seams,defects,breaks,four]
  omega

theorem board_stability (n : Nat) (hn : 20 ≤ n) (f : Field) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+3406+210*breaks n f+10*excess n f := by
  have A := seam_stability n f
  have s := split_side n hn
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have E := arms_count (coreSide n) (blocks n) hs
  have square : 3*n^2 = 3*(coreSide n)^2 +
      5*(12*coreSide n*blocks n+60*(blocks n)^2) := by
    conv => lhs; rw [s]
    grind
  have small : 2*(coreSide n)^2 ≤ coreSide n+1653 := by
    have hs' : coreSide n ≤ 29 := by unfold coreSide; omega
    have vv := Nat.mul_le_mul_right (coreSide n) hs'
    rw [Nat.pow_two]
    omega
  unfold excess
  omega

theorem optimal_rigidity (n : Nat) (hn : 20 ≤ n) (f : Field)
    (optimal : total n f = Digits.square n) :
    5 * defects n f ≤ 3474 + 210*breaks n f + 10*excess n f := by
  have := board_stability n hn f
  have := Rings.Corner.linear_surplus n hn
  omega

theorem arm_corollary (n : Nat) (hn : 20 ≤ n) (f : Field) (D : Nat)
    (faults_le : breaks n f ≤ 2*D+4) (extra_le : excess n f ≤ D) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+4246+430*D := by
  have := board_stability n hn f
  omega

end GuardStrips.Band
