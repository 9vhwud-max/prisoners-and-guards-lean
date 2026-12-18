import GuardStrips.FoldExampleLift

/-! # Three explicit ordinary boards, obtained by editing W₁₂₀

The source lists are ordered by row then column, exactly as in
`SquareHall.cells`. The proposed drop is one request, not one hole. -/
namespace GuardStrips.SquareHall.RigidCut.FoldExample
open Rings Wing
set_option maxHeartbeats 1200000

structure Example where
  A : List Point
  D : List Point
  centre : Point
  drop : Point
  shallow : Point
  deep : Point

def small : Example :=
  ⟨[(16,23),(16,25),(26,29),(26,31)],
   [(15,24),(17,24),(25,30),(27,30)], (15,22), (16,23), (16,23), (26,31)⟩

def marked : Example :=
  ⟨[(16,19),(16,21),(29,21),(31,21),(25,24),(27,24),(28,24),(29,24),(28,26),(26,27)],
   [(15,20),(17,20),(30,20),(30,22),(26,23),(28,23),(28,25),(29,25),(25,26),(27,26)],
   (25,28), (26,27), (16,19), (26,27)⟩

def paid : Example :=
  ⟨[(14,15),(24,23)], [(14,14),(14,16),(24,22),(24,24)],
   (13,14), (24,23), (14,15), (24,23)⟩

def board (e : Example) : Field := fun x y =>
  if (x,y) ∈ e.A then 1 else if (x,y) ∈ e.D then 0 else reference 120 x y

def keep (e : Example) (L : List Point) := e.A.filter (fun p => decide (p ∉ L))

def readMark (p : Point) := decide (exception (delta 120 p) (phase 120 p))

def witness (e : Example) (p q z : Point) :=
  full 120 (unionBoard 120 (board e)) z ∧ sees z p ∧ sees z q ∧
    (reference 120 z.1 z.2 = 1 ∨ z=p) ∧ (board e z.1 z.2 = 1 ∨ z=q)

instance (e : Example) (p q z : Point) : Decidable (witness e p q z) := by
  unfold witness full sees
  infer_instance

def shallowDeep (e : Example) :=
  TraceHall.quadrant 120 e.deep = TraceHall.quadrant 120 e.shallow ∧
  close (level 120 e.deep.1,level 120 e.deep.2)
    (level 120 e.shallow.1+10,level 120 e.shallow.2+10)

instance (e : Example) : Decidable (shallowDeep e) := by
  unfold shallowDeep close
  infer_instance

def verify (e : Example) : Bool :=
  let f := board e
  let g := lift e.A e.D
  let z := e.centre
  ((cells 120).all fun p =>
    decide (test (span 120 p.1 * span 120 p.2 - 1) (window f 120 p.1 p.2))) &&
  decide (plus 120 f = e.A ∧ minus 120 f = e.D) &&
  ((e.A ++ e.D).all fun p => decide
    ((12 ≤ p.1 ∧ 2*p.1+54 ≤ 120) ∧ (12 ≤ p.2 ∧ 2*p.2+54 ≤ 120))) &&
  (e.D.all fun q => e.A.any fun p =>
    (Probe.box q 1).any fun w => decide (witness e p q w)) &&
  decide (e.shallow ∈ e.A ∧ e.deep ∈ e.A ∧ shallowDeep e) &&
  decide ((e.A.map key).Nodup ∧ e.drop ∈ e.A) &&
  decide (1 ≤ z.1 ∧ 1 ≤ z.2 ∧ g z.1 z.2 = 1 ∧ around (view g z.1 z.2) = 5) &&
  checkLift (keep e [e.drop]) e.D

theorem certificates : verify small = true ∧ verify marked = true ∧ verify paid = true := by
  native_decide

end GuardStrips.SquareHall.RigidCut.FoldExample
