import GuardStrips.ClusterSearch

/-! Independent second layer of the local certificate. -/
namespace GuardStrips.SquareHall.RigidCut.Cluster

theorem certified_six : ∀ i j, check 5 i j = true := by native_decide

end GuardStrips.SquareHall.RigidCut.Cluster
