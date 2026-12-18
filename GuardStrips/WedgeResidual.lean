import GuardStrips.WedgeCredit
import GuardStrips.WedgeLaw
import GuardStrips.RigidCylinder

/-! The exact cylinder shortfall equals the sum of local window residuals
divided by 1040. Because 2*n is even, the two inserted alternating rows
already fit one horizontal period. No doubling convention in the result. -/
namespace GuardStrips.Arms
open Rigid

/-- Add an alternating pair in any common phase to the grafted cylinder. -/
def completion (n : Nat) (f : Rings.Field) (p : Plan) (v h : Bool) (phase : Nat) : Rigid.Grid :=
  withSeam (hybrid n f p v h) (5*Band.blocks n+3) phase

def residual (n : Nat) (f : Rings.Field) (p : Plan) (v h : Bool) (phase : Nat) : Rigid.Grid :=
  fun i j => slack (window (completion n f p v h phase) i j)

private theorem same_period {g : Rigid.Grid} {d n : Nat} (cy : Cylinder g d (2*n)) (phase : Nat) :
    PX (withSeam g d phase) (2*n) := by
  intro i j
  simp only [withSeam]
  split
  · omega
  · exact cy.px _ _

private theorem doubled {g : Rigid.Grid} {L : Nat} (px : PX g L) (d : Nat) :
    total d (L+L) g = 2*total d L g := by
  have twice (i : Nat) : sum (L+L) (g i) = 2 * sum L (g i) := by
    unfold sum
    simp only [List.range_add,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    have a : (fun j => g i (L+j)) = g i := by
      funext j
      rw [Nat.add_comm,px]
    rw [a,Nat.two_mul]
  have step (m w : Nat) : total (m+1) w g = total m w g + sum w (g m) := by
    simp [total,sum,List.range_succ]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [step,step,twice,ih,Nat.left_distrib]

private theorem completion_count {g : Rigid.Grid} {d n : Nat} (cy : Cylinder g d (2*n)) (phase : Nat) :
    total (d+2) (2*n) (withSeam g d phase) = total d (2*n) g + 2*n := by
  have h := withSeam.count cy phase
  rw [doubled (same_period cy phase)] at h
  omega

/-- Every summand is an actual nonnegative dual gap, not a truncated negative. -/
theorem residual_exact (n : Nat) (hn : 20 ≤ n) (f : Rings.Field) (ok : Rings.legal n f)
    (p : Plan) (v h : Bool) (phase i j : Nat) :
    residual n f p v h phase i j + lhs (window (completion n f p v h phase) i j) =
      rhs (window (completion n f p v h phase) i j) := by
  have cy := hybrid_cylinder n hn f ok p v h
  have law := withSeam.law (by omega) (by omega) cy phase
  exact Nat.sub_add_cancel (local_bound _ (law i j))

/-- One 4-by-5 residual per starting residue. Every unit of cylinder
shortfall corresponds to exactly 1040 units of slack. -/
theorem residual_credit (n : Nat) (hn : 20 ≤ n) (f : Rings.Field) (ok : Rings.legal n f)
    (p : Plan) (v h : Bool) (phase : Nat) :
    total (5*Band.blocks n+5) (2*n) (residual n f p v h phase) =
      1040 * credit n f p v h := by
  have cy := hybrid_cylinder n hn f ok p v h
  have law := withSeam.law (by omega) (by omega) cy phase
  have hx := same_period cy phase
  have hy := withSeam.py (hybrid n f p v h) (5*Band.blocks n+3) phase
  have a := balance (withSeam.bin cy phase) law hx hy
  rw [completion_count cy phase] at a
  have b : (5*Band.blocks n+3+2)*(2*n) = 5*(Band.blocks n*(2*n)) + 5*(2*n) := by
    rw [show 5*Band.blocks n+3+2=5*Band.blocks n+5 by omega,Nat.add_mul,Nat.mul_assoc]
  rw [b,show 5*Band.blocks n+3+2=5*Band.blocks n+5 by omega] at a
  unfold residual completion credit
  rw [Nat.add_mul (3*Band.blocks n) 2, Nat.mul_assoc 3]
  omega

theorem credit_zero_iff (n : Nat) (hn : 20 ≤ n) (f : Rings.Field) (ok : Rings.legal n f)
    (p : Plan) (v h : Bool) (phase : Nat) :
    credit n f p v h = 0 ↔ Tight (completion n f p v h phase) := by
  have a := residual_credit n hn f ok p v h phase
  constructor
  · intro e
    rw [e,Nat.mul_zero] at a
    have cy := hybrid_cylinder n hn f ok p v h
    have law := withSeam.law (by omega) (by omega) cy phase
    have bin := withSeam.bin cy phase
    have hx := same_period cy phase
    have hy := withSeam.py (hybrid n f p v h) (5*Band.blocks n+3) phase
    apply tight_of_eq bin law (by omega : 0<2*n) (by omega : 0<5*Band.blocks n+3+2) hx hy
    have b := balance bin law hx hy
    unfold residual completion at a
    rw [show 5*Band.blocks n+3+2=5*Band.blocks n+5 by omega] at b ⊢
    rw [a] at b
    omega
  · intro tight
    have z : residual n f p v h phase = (fun _ _ => 0) := by
      funext i j
      simp only [residual,slack,tight i j,Nat.sub_self]
    have zero (k : Nat) : sum k (fun _ => 0) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [sum,List.range_succ] using ih
    rw [z] at a
    simp only [total,zero] at a
    omega

end GuardStrips.Arms
