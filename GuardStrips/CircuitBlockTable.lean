import GuardStrips.CircuitBlockCheck

namespace GuardStrips.SquareHall.RigidCut.CircuitBlock

theorem table : ∀ i j, check 4 i j = true := by native_decide

end GuardStrips.SquareHall.RigidCut.CircuitBlock
