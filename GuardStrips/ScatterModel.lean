import GuardStrips.BulkGeometry

/-! Shift the four quadrants independently, increasing the room at both
the outside edges and the two central axes. -/
namespace GuardStrips.SquareHall

def shove (n N t : Nat) (x : Nat) :=
  if 2*x < n then x+10*t else x+(N-n-10*t)

def scatter (n N t : Nat) (p : Point) : Point :=
  (shove n N t p.1, shove n N t p.2)

end GuardStrips.SquareHall
