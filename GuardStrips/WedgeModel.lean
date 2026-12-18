import GuardStrips.ArmModel
import GuardStrips.Cylinder

/-! Graft a single trapezoid into a horizontally periodic optimal stripe.
No agreement is required of the two boards. At the join keep the
intersection, and sacrifice at most one short row at the core. -/
namespace GuardStrips.Arms
open Rings Band

def zone (n t x : Nat) : Prop :=
  t < 5*blocks n ∧ t+5 ≤ x ∧ x+t+5 < n

instance (n t x : Nat) : Decidable (zone n t x) := by unfold zone; infer_instance

def rim (n t x : Nat) : Prop := x ≤ t+8 ∨ n ≤ x+t+9

instance (n t x : Nat) : Decidable (rim n t x) := by unfold rim; infer_instance

def extra (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if rim n t x then actual n f v h t x - target p v h t x else 0

def missing (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if rim n t x then target p v h t x - actual n f v h t x else 0

def graft (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if zone n t x then
    if t+1 = 5*blocks n then 0
    else if rim n t x then min (actual n f v h t x) (target p v h t x)
    else actual n f v h t x
  else target p v h t x

def hybrid (n : Nat) (f : Field) (p : Plan) (v h : Bool) : Rigid.Grid :=
  fun t x => graft n f p v h t (x%(2*n))

def edgeDistance (n : Nat) (f : Field) (p : Plan) : Nat :=
  amount n (extra n f p) + amount n (missing n f p)

end GuardStrips.Arms
