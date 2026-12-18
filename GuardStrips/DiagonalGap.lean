import GuardStrips.SquareHallModel

/-! Absolute difference between the depths of the two coordinates. -/
namespace GuardStrips.SquareHall

def gap (n : Nat) (p : Point) : Nat :=
  let x := min p.1 (n-1-p.1)
  let y := min p.2 (n-1-p.2)
  (x-y)+(y-x)

end GuardStrips.SquareHall
