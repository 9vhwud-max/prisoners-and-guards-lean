import GuardStrips.ClusterSearch

/-! # Disjoint branching for a minimal active deficit

A branch names the first *actual* change in a list. Earlier choices
remain excluded at all descendants. Window checks are only needed
around the newest addition; skipping other centres cannot prove a
false exclusion. An unresolved node returns false, not true. -/
namespace GuardStrips.SquareHall.RigidCut.Split
open Rings Hall Wing Probe Cluster

def branch (g : Point → List Point → Bool) : List Point → List Point → Bool
  | [], _ => true
  | p::ps, ban =>
    if p ∈ ban then branch g ps ban
    else g p ban && branch g ps (p::ban)

def loadAt (A D : List Point) (a : Point) :=
  around fun i j => paint A D (a.1+i-1) (a.2+j-1)

def run (b : Nat) : Nat → List Point → List Point → List Point → List Point → Bool
  | 0, _, _, _, _ => false
  | _+1, [], _, _, _ => false
  | fuel+1, a::as, D, na, nd =>
    let A := a::as
    if (A ++ D).all Cluster.safe then
      if 4+b < loadAt A D a + D.length then true
      else match (a :: Probe.box a 1).find? (bad A D) with
      | some z =>
        if b ≤ D.length then true
        else branch (fun q t => run b fuel A (q::D) na t)
          ((Probe.box z 1).filter (fresh D 1)) nd
      | none =>
        let F := focus A D
        if 0 < F.length ∧ (zone A F).length ≤ F.length then
          branch (fun p t => run b fuel (p::A) D t nd)
            ((F.flatMap fun q => Probe.box q 2).eraseDups.filter (fresh A 0)) na
        else false
    else false

def test (b : Nat) (i : Fin 12) (j : Fin 10) : Bool :=
  if exception ((i.val:Int)-3) j.val then run b (2*b+1) [root i j] [] [] [] else true

end GuardStrips.SquareHall.RigidCut.Split
