import GuardStrips.CircuitCostFront

/-! # Patch coordinates near an extremal deletion -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2000000

def o : Point := (6,6)
def pos (q p : Point) : Point := (q.1+p.1-6,q.2+p.2-6)
def sample (q : Point) : Field := fun x y =>
  if x≤12 ∧ y≤12 then template (q.1+x-6) (q.2+y-6) else 0
def actual (n : Nat) (g : Field) (q : Point) : Field := fun x y =>
  if pos q (x,y) ∈ plus n g then 1 else if pos q (x,y) ∈ minus n g then 0 else sample q x y

end GuardStrips.SquareHall.RigidCut.Cost.Twin
