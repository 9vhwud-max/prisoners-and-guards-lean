import GuardStrips.WedgeModel

/-! The exact shortfall of the grafted cylinder on a single side,
measured in occupants, relative to the sharp stripe bound. -/
namespace GuardStrips.Arms
open Rings

def credit (n : Nat) (f : Field) (p : Plan) (v h : Bool) : Nat :=
  (3*Band.blocks n+2)*(2*n) - Rigid.total (5*Band.blocks n+3) (2*n) (hybrid n f p v h)

end GuardStrips.Arms
