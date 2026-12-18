import GuardStrips.BandGeometry

/-!
# Sharpness witness for the mixed-bound coefficient

Four disjoint ribbons are planted on actual square boards. Their period
of three layers has populations 5, 7, 6. This gives a sharp obstruction
to improving a *seam inequality* on legal boards. It does not give
near-optimal populations on the whole square.
-/
namespace GuardStrips.Band.Flux
open Rings

def side (q : Nat) := 30*q+30

def word (t : Nat) : M := if t%3 = 0 then 409 else if t%3 = 1 then 319 else 483

def tile (x y : Nat) : Nat :=
  if x ≤ y+4 ∧ y ≤ x+4 then ((word (min x y)).val.testBit (x+4-y)).toNat else 0

def crop (q x y : Nat) :=
  if 5 ≤ min x y ∧ min x y ≤ 15*q+6 then tile x y else 0

def depth (q x : Nat) := min x (side q-1-x)

def ribbons (q : Nat) : Field := fun x y => crop q (depth q x) (depth q y)

/-- All 27 possible positions of an occupied centre on the infinite ribbon. -/
private def stencil (k i : Nat) : Field :=
  fun a b => tile (k+2+(i-4)+a) (k+2+(4-i)+b)

set_option maxHeartbeats 5000000 in
private theorem checked_stencils : ∀ k : Fin 3, ∀ i : Fin 9,
    Rings.test 8 (stencil k.val i.val) := by decide +kernel

private theorem period (x y d : Nat) (hd : d%3 = 0) : tile (x+d) (y+d) = tile x y := by
  have plus : min (x+d) (y+d) % 3 = min x y % 3 := by omega
  have sub : x+d+4-(y+d) = x+4-y := by omega
  have eq : x+d ≤ y+d+4 ∧ y+d ≤ x+d+4 ↔ x ≤ y+4 ∧ y ≤ x+4 := by omega
  simp only [tile,eq,word,plus,sub]

private theorem around_mono {v w : Field}
    (le : ∀ a b, a ≤ 2 → b ≤ 2 → v a b ≤ w a b) : around v ≤ around w := by
  have l (a b : Fin 3) := le a.val b.val (by omega) (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l 0 0) (l 1 0)) (l 2 0))
      (l 0 1)) (l 2 1)) (l 0 2)) (l 1 2)) (l 2 2)

private theorem crop_around (q x y : Nat) (occ : crop q x y ≠ 0) :
    crop q x y = 1 ∧ around (fun a b => crop q (x-1+a) (y-1+b)) ≤ 4 := by
  have act : 5 ≤ min x y ∧ min x y ≤ 15*q+6 := by
    by_cases h : 5 ≤ min x y ∧ min x y ≤ 15*q+6
    · exact h
    · simp [crop,h] at occ
  have range : x ≤ y+4 ∧ y ≤ x+4 := by
    by_cases h : x ≤ y+4 ∧ y ≤ x+4
    · exact h
    · simp [crop,act,tile,h] at occ
  let k := min x y % 3
  let i := x+4-y
  let d := min x y-k-3
  have hd : d%3=0 := by unfold d k; omega
  have eq (a b : Nat) : tile (x-1+a) (y-1+b) = stencil k i a b := by
    unfold stencil
    -- Translate the small canonical stencil to the original position.
    have left : x-1+a = k+2+(i-4)+a+d := by unfold d k i; omega
    have right : y-1+b = k+2+(4-i)+b+d := by unfold d k i; omega
    rw [left,right,period _ _ d hd]
  have centre : crop q x y = stencil k i 1 1 := by
    rw [crop,ite_eq_left act]
    simpa only [show x-1+1=x by omega,show y-1+1=y by omega] using
      (eq 1 1 : tile (x-1+1) (y-1+1) = _)
  have u : Rings.test 8 (stencil k i) := checked_stencils ⟨k,by unfold k; omega⟩ ⟨i,by unfold i; omega⟩
  rcases u with z|⟨one,ok⟩
  · exact False.elim (occ (centre.trans z))
  refine ⟨centre.trans one,Nat.le_trans (around_mono (w:=stencil k i) ?_) (by omega)⟩
  intro a b _ _
  simp only [crop,eq]
  split <;> omega

private def mirror (q x a : Nat) := if x ≤ side q-1-x then a else 2-a

private theorem reflected (q x y : Nat) (v : Field) :
    around (fun a b => v (mirror q x a) (mirror q y b)) = around v := by
  by_cases X : x ≤ side q-1-x <;> by_cases Y : y ≤ side q-1-y <;>
    simp [around,mirror,X,Y] <;> omega

theorem ribbons_legal (q : Nat) : legal (side q) (ribbons q) := by
  intro x y hx hy
  by_cases empty : ribbons q x y = 0
  · exact Or.inl empty
  let X := depth q x
  let Y := depth q y
  have occ : crop q X Y ≠ 0 := empty
  have room : 5 ≤ X ∧ X ≤ 15*q+10 ∧ 5 ≤ Y ∧ Y ≤ 15*q+10 := by
    unfold crop tile at occ
    split at occ
    · split at occ <;> omega
    · contradiction
  have sx : span (side q) x = 3 := by
    unfold span
    have : 5 ≤ depth q x := room.1
    unfold depth at this
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have sy : span (side q) y = 3 := by
    unfold span
    have : 5 ≤ depth q y := room.2.2.1
    unfold depth at this
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have coord (z a : Nat) (lo : 5 ≤ depth q z) (hi : depth q z ≤ 15*q+10) (ha : a≤2) :
      depth q (z+a-1) = depth q z - 1 + mirror q z a := by
    unfold depth side at lo hi
    unfold depth mirror side
    split <;> omega
  obtain ⟨one,bound⟩ := crop_around q X Y occ
  right
  refine ⟨one,?_⟩
  rw [sx,sy]
  rw [← reflected q x y] at bound
  have le : around (window (ribbons q) (side q) x y) ≤
      around (fun a b => crop q (X-1+mirror q x a) (Y-1+mirror q y b)) := by
    apply around_mono
    intro a b ha hb
    simp only [window,pad]
    split
    · omega
    simp only [ribbons,coord x a room.1 room.2.1 ha,
      coord y b room.2.2.1 room.2.2.2 hb,X,Y]
    exact Nat.le_refl _
  omega

end GuardStrips.Band.Flux
