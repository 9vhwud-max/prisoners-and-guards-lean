import GuardStrips.BandFree

/-! Universal free-band budget. Each of four steps scores its
outgoing mask; the final state supplies the fifth score directly. -/
namespace GuardStrips.Band.Free

def finish (v : Best) (a : M) : Bool :=
  match v with
  | none => true
  | some (s,_) => decide (s + 2*pop a ≤ 66)

def result : Layer 9 := run (run (run (run initial)))

def verify : Bool :=
  let u := result
  (List.finRange 512).all fun a : M =>
    (List.finRange 512).all fun b : M => finish (read u a b) a

theorem checked : verify = true := by native_decide

end GuardStrips.Band.Free
