import GuardStrips.CircuitTwinScan
import GuardStrips.CircuitTwinLift

namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000


private theorem table : ∀ i : Fin 10, ∀ j : Fin 19,
    verify true (sample (10+i.val,10+i.val+j.val)) = true ∧
    (j.val ≤ 4 → verify true (sample (10+i.val+j.val,10+i.val)) = true) ∧
    (4 ≤ j.val → verify false (sample (10+i.val+j.val,10+i.val)) = true) := by native_decide

theorem verified (left : Bool) (q : Point) (h : 12≤q.1) (k : 12≤q.2)
    (cut : if left then q.1 ≤ q.2+4 else q.2+4 ≤ q.1) :
    verify left (sample q) = true := lift verify table left q h k cut

end GuardStrips.SquareHall.RigidCut.Cost.Twin
