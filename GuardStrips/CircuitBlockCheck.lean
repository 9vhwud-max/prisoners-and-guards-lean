import GuardStrips.ClusterSix

/-! # Detecting small tight cuts through a marked request

Use only ordinary Hall, not strict reverse Hall: a new peer is forced
when all the known requests together are fewer than the known holes.
Testing equality instead of allowing it would exclude legitimate tight
cuts and would not prove strict expansion. -/
namespace GuardStrips.SquareHall.RigidCut.CircuitBlock
open Hall Rings Wing Probe Cluster
set_option maxHeartbeats 1800000

def search (b : Nat) : Nat → List Point → List Point → Bool
  | 0, _, _ => false
  | fuel+1, A, D =>
    if (A ++ D).all Cluster.safe then
      match (centres A).find? (bad A D) with
      | some c =>
        if b ≤ D.length then true
        else ((Probe.box c 1).filter (fresh D 1)).all fun q => search b fuel A (q::D)
      | none =>
        if A.length < D.length then
          (D.flatMap (fun q => Probe.box q 2) |>.eraseDups |>.filter (fresh A 0)).all
            fun p => search b fuel (p::A) D
        else false
    else false

def check (b : Nat) (i : Fin 12) (j : Fin 10) : Bool :=
  if exception ((i.val:Int)-3) j.val then search b (2*b+1) [root i j] [] else true

end GuardStrips.SquareHall.RigidCut.CircuitBlock
