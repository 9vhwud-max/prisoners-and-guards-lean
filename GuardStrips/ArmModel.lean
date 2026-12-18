import GuardStrips.BandWindow
import GuardStrips.BandStability

/-! Actual straight arms, in absolute column or row coordinates.
The vertical flag selects columns; the high flag selects right or bottom.
A schedule is allowed to depend on both flags and on the block index.
Only parity matters. No choice is made for the free central square. -/
namespace GuardStrips.Arms
open Rings Band

abbrev Plan := Bool → Bool → Nat → Nat
abbrev Values := Bool → Bool → Nat → Nat → Nat

def actual (n : Nat) (f : Field) : Values := fun v h t x =>
  let y := if h then n-1-t else t
  if v then f y x else f x y

def target (p : Plan) : Values := fun v h t x =>
  Diagonal.stripe t (x + p v h (t/5))

def diff (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if actual n f v h t x = target p v h t x then 0 else 1

def line (n : Nat) (g : Values) (v h : Bool) (t : Nat) : Nat :=
  ((List.range (n-2*t-10)).map fun i => g v h t (t+5+i)).sum

def layer (n : Nat) (g : Values) (t : Nat) : Nat :=
  line n g false false t + line n g false true t +
  line n g true false t + line n g true true t

def block (n : Nat) (g : Values) (j : Nat) : Nat :=
  layer n g j + layer n g (j+1) + layer n g (j+2) +
  layer n g (j+3) + layer n g (j+4)

def fold (n : Nat) (g : Values) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => block n g j + fold n g (j+5) k

def amount (n : Nat) (g : Values) := fold n g 0 (blocks n)
def distance (n : Nat) (f : Field) (p : Plan) := amount n (diff n f p)
def straight (n : Nat) (f : Field) := ∃ p, distance n f p = 0

end GuardStrips.Arms
