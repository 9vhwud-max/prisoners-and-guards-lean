import GuardStrips.FluxCount
import GuardStrips.BandOver

/-!
No rational coefficient smaller than seven, with any additive constant,
bounds either seam mass above the 212k reference or the signed residual
from V6. The witnesses are legal boards, not just paths of the relaxed
transfer. This sharpness concerns only the seam estimates.
-/
namespace GuardStrips.Band.Flux
open Rings

/-- For sharpness any O(1) endpoint allowance suffices. Using only the
byte width avoids depending on the older native potential certificate. -/
private theorem endpoint (n : Nat) (f : Field) (t : Nat) : boundary n f t ≤ 1020 := by
  have u (e s : Bool) : potential (trace n f e s) t < 256 := Nat.mod_lt _ (by decide)
  have := u false false
  have := u true false
  have := u false true
  have := u true true
  simp only [boundary,four]
  omega

theorem sharp (a b C N : Nat) (small : a < 7*b) :
    ∃ n f, 20 ≤ n ∧ N ≤ n ∧ legal n f ∧
      b*(212*blocks n) + a*breaks n f + C < b*(2*seams n f) ∧
      b*under n f + a*breaks n f + C < b*over n f := by
  let q := 1232*b+4*a+C+N+1
  have gap : a*q+q ≤ 7*(b*q) := by
    have h := Nat.mul_le_mul_right q small
    rw [Nat.succ_mul,Nat.mul_assoc] at h
    exact h
  have big : 1232*b+4*a+C < q := by unfold q; omega
  have room : N ≤ q := by unfold q; omega
  let n := side q
  let f := ribbons q
  have base : b*(212*blocks n) + a*breaks n f + C + b*1020 < b*(2*seams n f) := by
    have bound := Nat.mul_le_mul_left a (breaks_count n f)
    have k : blocks n = 3*q+1 := blocks_side q
    have count : seams n f = 360*q := seam_ribbons q
    rw [k,count,Nat.mul_left_comm b 212,Nat.mul_add b,Nat.mul_left_comm b 3,
      Nat.mul_left_comm b 2,Nat.mul_left_comm b 360,Nat.mul_comm b 1020,Nat.mul_one]
    rw [k,Nat.mul_left_comm a 4,Nat.mul_add a,Nat.mul_left_comm a 3,Nat.mul_one] at bound
    omega
  refine ⟨n,f,by unfold n side; omega,by unfold n side; omega,ribbons_legal q,by omega,?_⟩
  have bal := congrArg (fun x => b*x) (seam_balance n f)
  simp only [Nat.mul_add] at bal
  have := Nat.mul_le_mul_left b (endpoint n f (5*blocks n))
  omega

end GuardStrips.Band.Flux
