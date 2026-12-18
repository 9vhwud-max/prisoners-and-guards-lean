import GuardStrips.ArmCore
import GuardStrips.WedgeEdge
import GuardStrips.WedgeCredit

/-! Pay back the exact shortfall of each auxiliary cylinder. Replacing
all four populations by their respective upper bounds too early would
lose this correction. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

def credits (n : Nat) (f : Field) (p : Plan) : Nat :=
  credit n f p false false + credit n f p false true +
  credit n f p true false + credit n f p true true

theorem side_paid (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) :
    sum (5*blocks n) (line n (actual n f) v h) + credit n f p v h ≤
      sum (5*blocks n) (line n (target p) v h) +
      sum (5*blocks n) (line n (extra n f p) v h) + 21 := by
  have := side_balance n hn f ok p v h
  have := hybrid_bound n hn f ok p v h
  unfold credit
  omega

theorem actual_paid (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    amount n (actual n f) + credits n f p ≤
      arms (coreSide n) (blocks n) + amount n (extra n f p) + 84 := by
  have := side_paid n hn f ok p false false
  have := side_paid n hn f ok p false true
  have := side_paid n hn f ok p true false
  have := side_paid n hn f ok p true true
  rw [← amount_target n hn p]
  simp only [amount_sides,credits]
  omega

theorem graft_paid (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    5*(total n f + credits n f p) ≤
      5*(seams n f + arms (coreSide n) (blocks n) + amount n (extra n f p) + 84) +
      (3*(coreSide n)^2+6*coreSide n+3) := by
  have := partition n hn f ok
  have := core_density n hn f ok
  have := actual_paid n hn f ok p
  omega

end GuardStrips.Arms
