import GuardStrips.FluxData
import GuardStrips.BandFreeBound

/-!
A single potential charges 53 per compatible block and 60 per free
block. Both transfers score twice the outgoing population, in the
same orientation, so their inequalities can be mixed in any order.
-/
namespace GuardStrips.Band.Flux

def psi (a b : M) : Nat :=
  (packed[a.val]?.getD 0 >>> (4*b.val)) % 16

def beginLayer : Layer 9 := tab (fun a b => some (psi a b,false))

def fixed (p : Phase) : Layer 9 :=
  run (run (run (run (run beginLayer p 1) p 2) p 3) p 4) p 5

def free : Layer 9 :=
  Free.run (Free.run (Free.run (Free.run (Free.run beginLayer))))

def fits (v : Best) (limit : Nat) : Bool :=
  match v with
  | none => true
  | some (z,_) => decide (z ≤ limit)

def check (u : Layer 9) (cost : Nat) : Bool :=
  (List.finRange 512).all (fun a : M =>
    (List.finRange 512).all fun b : M => fits (read u a b) (cost + psi a b))

theorem bounded : (List.finRange 512).all (fun a : M =>
    (List.finRange 512).all fun b : M => decide (psi a b ≤ 6)) = true := by native_decide

theorem free_check : check free 60 = true := by native_decide
theorem fixed0 : check (fixed 0) 53 = true := by native_decide
theorem fixed1 : check (fixed 1) 53 = true := by native_decide
theorem fixed2 : check (fixed 2) 53 = true := by native_decide
theorem fixed3 : check (fixed 3) 53 = true := by native_decide

end GuardStrips.Band.Flux
