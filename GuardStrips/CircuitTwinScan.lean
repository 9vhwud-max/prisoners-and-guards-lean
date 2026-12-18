import GuardStrips.CircuitTwinDefs
import GuardStrips.CircuitTwinEnds

/-! # A two-centre frontier test

Work in a 13 by 13 square centred at the first deletion. The two
queries are at Chebyshev distance at most two. Around either query
we need its radius-two actual occupancy and at most a radius-four
background to screen locally impossible extensions. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000

def occupy (g : Field) (p : Point) : Field :=
  fun x y => if (x,y)=p then 1 else g x y

/-- Universal quantification over possible extensions. A site already
present is mandatory. Every insertion must pass on the current partial
field; uncommitted occupied cells can only make the test harder. -/
def casesOnSites (K : Field → Bool) : List Point → Field → Bool
  | [], g => K g
  | p :: ps, g =>
    casesOnSites K ps g && (g p.1 p.2 == 1 ||
      let h := occupy g p
      !Probe.pass h p || casesOnSites K ps h)

def cheap (X : List Point) (test : List Point → Bool) : Bool :=
  test [] || X.any fun p => test [p] || X.any fun r => test [p,r]

def extrasAt (v g : Field) (p : Point) :=
  (Probe.box p 2).filter fun a => v a.1 a.2 == 0 && g a.1 a.2 == 1

def pay (v g : Field) (p : Point) : Bool :=
  cheap (extrasAt v g p) (fun D => Probe.pass (undoLocal g p D) p)

def more (v g : Field) (p : Point) : Bool :=
  (v p.1 p.2 == 1 && g p.1 p.2 == 0) &&
  casesOnSites (fun w => pay v w p)
    ((Probe.box p 2).filter fun y => decide (y ∉ Probe.box o 2)) g

/-- At this point all 25 bits around the first hole are fixed. -/
def solve (v g : Field) : Bool :=
  pay v g o || (Probe.box o 2).any (more v g)

def old (v : Field) :=
  (Probe.box o 2).filter fun p => v p.1 p.2 == 1 && decide (p ≠ o)

def blanks (v : Field) :=
  (Probe.box o 2).filter fun p => v p.1 p.2 == 0

def saved (v g : Field) : Bool :=
  let X := extrasAt v g o
  cheap X (covers X) || casesOnSites (solve v) (old v) g

def background (left : Bool) (v : Field) : Field :=
  fun x y => if before left (x,y) o then v x y else 0

def verify (left : Bool) (v : Field) : Bool :=
  (v o.1 o.2 != 1) || casesOnSites (saved v) (blanks v) (background left v)

end GuardStrips.SquareHall.RigidCut.Cost.Twin
