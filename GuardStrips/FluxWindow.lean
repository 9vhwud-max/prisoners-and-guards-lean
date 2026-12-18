import GuardStrips.BandFreeWindow

/-! The free-band lemma of V6 tests four successive internal layers.
To also test the fifth we apply the same lemma one layer farther in.
Padding the opposite two edges preserves the corner coordinates and
makes the side hypothesis valid even in the final block. -/
namespace GuardStrips.Band.Flux
open Rings

private def shift (e : Bool) : Nat := if e then 2 else 0

private def extend (n : Nat) (f : Field) (e s : Bool) : Field := fun x y =>
  if x < shift e ∨ y < shift s ∨ n+shift e ≤ x ∨ n+shift s ≤ y then 0
  else f (x-shift e) (y-shift s)

private theorem shift_le (e : Bool) : shift e ≤ 2 := by cases e <;> decide

private theorem same_pad (n : Nat) (f : Field) (e s : Bool) (x y : Nat) :
    pad (extend n f e s) (n+2) (x+shift e) (y+shift s) = pad f n x y := by
  have := shift_le e
  have := shift_le s
  unfold pad extend
  repeat' first | split | omega | (congr 1 <;> omega)

private theorem weak_span (n x : Nat) (e : Bool) :
    span n x ≤ span (n+2) (x+shift e) := by
  have := shift_le e
  unfold span
  repeat' first | omega | split

private theorem safe {n : Nat} {f : Field} (ok : legal n f) (e s : Bool) :
    legal (n+2) (extend n f e s) := by
  intro x y hx hy
  by_cases empty : x < shift e ∨ y < shift s ∨ n+shift e ≤ x ∨ n+shift s ≤ y
  · exact .inl (by simp [extend,empty])
  let X := x-shift e
  let Y := y-shift s
  have eq : extend n f e s x y = f X Y := by simp [extend,empty,X,Y]
  have w : window (extend n f e s) (n+2) x y = window f n X Y := by
    funext i j
    unfold window
    rw [show x+i = X+i+shift e by unfold X; omega,show y+j=Y+j+shift s by unfold Y; omega]
    exact same_pad n f e s _ _
  rw [eq,w]
  rcases ok X Y (by unfold X; omega) (by unfold Y; omega) with z|⟨o,r⟩
  · exact .inl z
  have b := Nat.mul_le_mul (weak_span n X e) (weak_span n Y s)
  rw [show X+shift e=x by unfold X; omega,show Y+shift s=y by unfold Y; omega] at b
  exact .inr ⟨o,by omega⟩

private theorem same_trace {n t : Nat} (f : Field) (e s : Bool) (ht : t+4 < n) :
    trace (n+2) (extend n f e s) e s t = trace n f e s t := by
  have u (a : Bool) (x : Nat) (hx : x<n) :
      (if a then n+2-1-x else x) = (if a then n-1-x else x) + shift a := by
    cases a <;> simp [shift] <;> omega
  have all (i : Nat) (hi : i ∈ List.range 9) :
      view (n+2) (extend n f e s) e s t i = view n f e s t i := by
    have := List.mem_range.mp hi
    dsimp only [view]
    rw [u e (t+(i-4)) (by omega),u s (t+(4-i)) (by omega)]
    have x : (if e then n-1-(t+(i-4)) else t+(i-4)) < n := by split <;> omega
    have y : (if s then n-1-(t+(4-i)) else t+(4-i)) < n := by split <;> omega
    rw [extend,ite_eq_right (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel]
  have bits : ((List.range 9).map fun i =>
      decide (view (n+2) (extend n f e s) e s t i = 1)) =
      ((List.range 9).map fun i => decide (view n f e s t i = 1)) := by
    apply List.map_congr_left
    intro i hi
    rw [all i hi]
  apply Fin.ext
  exact congrArg (fun b : List Bool => (BitVec.ofBoolListLE b).toNat) bits

theorem fifth_layer {n j : Nat} {f : Field} (ok : legal n f)
    (hn : 2*j+30 ≤ n) (e s : Bool) :
    let u := trace n f e s
    Free.allowed (u (j+4)) (u (j+5)) (u (j+6)) = true := by
  have H := Free.one_layer (j:=j+1) (safe ok e s) (by omega) e s 3 (by decide)
  change Free.allowed (trace (n+2) (extend n f e s) e s (j+4))
    (trace (n+2) (extend n f e s) e s (j+5))
    (trace (n+2) (extend n f e s) e s (j+6)) = true at H
  rw [same_trace f e s (by omega),same_trace f e s (by omega),same_trace f e s (by omega)] at H
  exact H

end GuardStrips.Band.Flux
