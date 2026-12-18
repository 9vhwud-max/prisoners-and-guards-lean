import GuardStrips.CircuitBranch

namespace GuardStrips.SquareHall.RigidCut.Split

theorem checked : ∀ i j, test 6 i j = true := by native_decide

end GuardStrips.SquareHall.RigidCut.Split
