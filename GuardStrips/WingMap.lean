import GuardStrips.CornerNormalTemplate

/-! # Separating the two straight wings of the corner template

After packing the four quadrants, move every point twenty steps farther
from the diagonal. On the left of the diagonal the NW word is already
a vertical stripe, including the four masked offsets and the diagonal.
On the right it is a horizontal stripe from offset five on.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal

def delta (n : Nat) (p : Point) : Int := (level n p.1 : Int) - level n p.2

def outer (n : Nat) (p : Point) : Prop := delta n p ≤ -4 ∨ 9 ≤ delta n p

def pureZone (n : Nat) (p : Point) : Prop := delta n p ≤ 0 ∨ 5 ≤ delta n p

theorem delta_step {n : Nat} {p q : Point} (c : close p q) :
    delta n p ≤ delta n q+4 ∧ delta n q ≤ delta n p+4 := by
  have a {x y : Nat} (e : x ≤ y+2) (d : y ≤ x+2) :
      level n x ≤ level n y+2 ∧ level n y ≤ level n x+2 := by unfold level; omega
  have := a c.1 c.2.1
  have := a c.2.2.1 c.2.2.2
  unfold delta
  omega

theorem pure_near {n : Nat} {p q : Point} (a : outer n p) (c : close p q) :
    pureZone n q ∧ (delta n p ≤ 0 ↔ delta n q ≤ 0) := by
  have := delta_step (n:=n) c
  unfold outer at a
  unfold pureZone
  omega

theorem left_stripe (x y : Nat) (d : x ≤ y) :
    template x y = Diagonal.stripe x y := by
  simp only [template,Diagonal.corner,Bool.false_eq_true,false_and,ite_false,
    Nat.min_eq_left d,Nat.max_eq_right d,Nat.add_zero]
  split
  · have small : ∀ i : Fin 10, ∀ j : Fin 5,
        (((Diagonal.masks[i.val]?).getD 0).testBit (4-j.val)).toNat =
          Diagonal.stripe i.val (i.val+j.val) := by decide +kernel
    let i : Fin 10 := ⟨x%10,by omega⟩
    let j : Fin 5 := ⟨y-x,by omega⟩
    have e := small i j
    dsimp [i,j] at e
    rw [show 4+x-y=4-(y-x) by omega,e]
    unfold Diagonal.stripe
    rw [show x%10%5=x%5 by omega,show (1+(x%10+(y-x)))%2=(1+y)%2 by omega]
  · rfl

theorem right_stripe (x y : Nat) (d : y+5 ≤ x) :
    template x y = Diagonal.stripe y x := by
  simp [template,Diagonal.corner,Nat.min_eq_right (show y≤x by omega),
    Nat.max_eq_left (show y≤x by omega),show ¬x≤y+4 by omega]

def order (n : Nat) := side n + 40

def push (q : Point) : Point :=
  if q.1≤q.2 then (q.1,q.2+20) else (q.1+20,q.2)

def send (n : Nat) (p : Point) := push (pack n p)

def dx (n : Nat) (p : Point) := offset n p + if delta n p ≤ 0 then 0 else 20
def dy (n : Nat) (p : Point) := offset n p + if delta n p ≤ 0 then 20 else 0

variable {n : Nat} {p q : Point}

theorem send_eq (h : p ∈ cells n) :
    send n p = (level n p.1 + dx n p, level n p.2 + dy n p) := by
  rw [send,pack_eq h]
  by_cases e : delta n p ≤ 0 <;>
    simp only [push,dx,dy,e,ite_true,ite_false] <;>
    unfold delta at e <;> split <;> apply Prod.ext <;> simp only <;> omega

theorem send_inj (hn : 20 ≤ n) (p q : Point) (e : send n p = send n q) : p=q := by
  apply pack_inj hn
  unfold send push at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;>
    apply Prod.ext <;> omega

theorem send_far (h : p ∈ cells n) :
    NW (order n) (send n p) ∧ 20 ≤ gap (order n) (send n p) := by
  have a := pack_NW h
  unfold NW at a
  unfold send push order NW gap
  split <;> dsimp only <;> omega

theorem send_mem (h : p ∈ cells n) : send n p ∈ cells (order n) := by
  have a := (send_far h).1
  unfold NW at a
  rw [cells_mem]
  omega

theorem send_agrees (h : p ∈ cells n) (good : safe n p) (z : pureZone n p) :
    reference (order n) (send n p).1 (send n p).2 = reference n p.1 p.2 := by
  have a := pack_NW h
  have b := (send_far h).1
  unfold NW at a b
  rw [← pack_agrees h good,nw_reference (by omega) (by omega),
    nw_reference (by omega) (by omega)]
  rw [send,pack_eq h]
  unfold pureZone delta at z
  simp only [push]
  split
  · rw [left_stripe _ _ (by omega),left_stripe _ _ (by omega)]
    unfold Diagonal.stripe
    rw [show (1+(level n p.2+offset n p+20))%2=(1+(level n p.2+offset n p))%2 by omega]
  · rw [right_stripe _ _ (by omega),right_stripe _ _ (by omega)]
    unfold Diagonal.stripe
    rw [show (1+(level n p.1+offset n p+20))%2=(1+(level n p.1+offset n p))%2 by omega]

end GuardStrips.SquareHall.Wing
