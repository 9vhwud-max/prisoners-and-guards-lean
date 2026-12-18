import GuardStrips.CircuitTwinModel

namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000

def covers (X D : List Point) : Bool :=
  X.all fun p => decide (p ∈ D) || (!Front.near1 o p &&
    ((Probe.box o 1).all fun z => !Front.near1 z p || D.any (Front.near1 z)))

def undoLocal (f : Field) (p : Point) (D : List Point) : Field :=
  fun x y => if (x,y)=p then 1 else if (x,y)∈D then 0 else f x y

end GuardStrips.SquareHall.RigidCut.Cost.Twin
