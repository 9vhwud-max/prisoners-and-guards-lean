import GuardStrips.Results
import GuardStrips.Blocks
import GuardStrips.Seven
import GuardStrips.Period
import GuardStrips.Square
import GuardStrips.Optimal
import GuardStrips.Sharp
import GuardStrips.Capacity
import GuardStrips.Wider
import GuardStrips.WiderSymmetry
import GuardStrips.TerminalReach
import GuardStrips.ExactCylinder
import GuardStrips.RigidLimit
import GuardStrips.FlatStripe
import GuardStrips.ExtensionStrict
import GuardStrips.BandStability
import GuardStrips.BandWindow
import GuardStrips.BandRepair
import GuardStrips.RimLaw
import GuardStrips.BandSharp
import GuardStrips.TerminalLimit
import GuardStrips.FluxDense
import GuardStrips.SeamSwitchFamily
import GuardStrips.RimObstruction
import GuardStrips.RadiusThreshold
import GuardStrips.EdgeHallProfile
import GuardStrips.CylinderHallPriority
import GuardStrips.CornerWeights
import GuardStrips.BridgeRate
import GuardStrips.PatchScore
import GuardStrips.CornerNormalInfinite
import GuardStrips.DrainRate
import GuardStrips.TwinRelease
import GuardStrips.ForkReserve
import GuardStrips.ClusterSix
import GuardStrips.CostObstruction
import GuardStrips.CostTall
import GuardStrips.TraceHall
import GuardStrips.FoldExamplePack
import GuardStrips.FoldPacking
import GuardStrips.FoldLift
import GuardStrips.FoldSharp
import GuardStrips.LayerExample
import GuardStrips.LayerSixSharp
import GuardStrips.LayerPace
import GuardStrips.LayerSwap
import GuardStrips.LayerLinear
import GuardStrips.CircuitCloudMove

/-!
Public entry point. V14: SquareHall.Layer.Wall.obstruction_periods,
SquareHall.Layer.Chain.trade, SquareHall.Layer.Winding.both_fail,
SquareHall.Layer.Winding.linear and not_sublinear.
V13: SquareHall.Fold.capacity, price, rank_five, Sharp.sharp,
phase_matching, disjoint_clashes, Strip.exact_period, Strip.equivariant,
SquareHall.RigidCut.FoldHall.signed, FoldExample.marked_not_covered.
Universal cancellation fails; unrestricted regular Hall is still open here.
V12: Pressure.Trace.square_upper, strict,
SquareHall.TracePlant.rate, SquareHall.RigidCut.TraceHall.matching,
collision, cover, strip and finite, SquareHall.RigidCut.TraceCut.debt;
Pressure.Flow.obstruction56 and Pressure.Flow.Tall.obstruction65.
V11: SquareHall.RigidCut.Cluster.match_six, seven, area_price,
SquareHall.RigidCut.ForkLocal.alternative, binary, reserve,
tree_bound, SquareHall.RigidCut.Frost.sharp_obstruction, crossed,
SquareHall.Thaw.obstruction and SquareHall.ForkExample.converse_fails.
V10: Hearth.core_matching, Twin.linked and SquareHall.DrainBoard.canonical_frozen.
V9: Ledge.interface_matching, SquareHall.regular_iff_template,
SquareHall.Wing.joint_defect, SquareHall.Bridge.obstruction_iff,
SquareHall.Bridge.local_area and SquareHall.Bridge.restricted.
The regular Hall condition and the unrestricted coefficient remain open.
V8: SquareHall.route_optimal, SquareHall.fifth_iff_hall,
SquareHall.width_upgrade, SquareHall.protected_hall, Arms.Exchange.all_radii,
Arms.EdgeSwitch.radius_threshold and CornerDual.obstruction5.
These reduce, but do not settle, the unrestricted square problem.
V7: Arms.population_identity, Arms.optimal_iff,
Arms.Exchange.max_cut, Arms.Exchange.local_fifth, Arms.SeamSwitch.separation,
Band.Flux.charge, Band.Flux.dense_sharp and Arms.flux_edge.
The fifth for unrestricted squares is still conditional.
V6: Arms.rim_stability, Arms.rim_fifth,
Arms.Switch.family and Arms.Switch.separation, Extension.optimal_sparse.
Arms.fifth_from_rim is conditional, not a solution for all squares.
V5: see Rings.Corner.linear_surplus and
Extension.square_upper_clean for ordinary squares, Band.board_stability
for the seam criterion, Rigid.strip_rate and Rigid.cylinder_equality_iff
for rigidity, rectangle_eight and rectangle_nine for exact tails.
For all square sizes see
`GuardStrips.Rings.exact_square` and `GuardStrips.Rings.linear_surplus`.
For the sharp square bound see
`GuardStrips.Rings.Optimal.best_constant` and
`GuardStrips.Rings.Optimal.strict_surplus`. Other results:
`GuardStrips.rectangle_four`,
`GuardStrips.Rings.bounded_deficit`, `GuardStrips.eventual_periodicity`,
`GuardStrips.rectangle_seven`,
`GuardStrips.rectangle_six`, `GuardStrips.height1` through `height6`,
`GuardStrips.Exact.six_census` and `GuardStrips.Exact.classification`.
-/
