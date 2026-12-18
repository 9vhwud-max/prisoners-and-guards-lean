import GuardStrips.FoldGain
import GuardStrips.TraceMap

/-! # Diagonal orbits of an edit

We place k copies per corner, but insert only in the middle k-2n
copies. The two collars supply every deletion needed by the periodic
pattern. Intermediate stages need only be binary.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

def east (i : Nat) := decide (2 ≤ i%4)
def south (i : Nat) := decide (i%2=1)
def slot (n N i : Nat) := J n N (i/4) (east i) (south i)

def live (n k i : Nat) (s : Point → Prop) (a : Point) : Prop :=
  n ≤ i/4 ∧ i/4+n < k ∧ s a

noncomputable def stack (n N k : Nat) (f : Field) (s : Point → Prop) : Nat → Field
  | 0 => reference N
  | i+1 => overlay n f (reference n) (stack n N k f s i) (slot n N i) (live n k i s)

def later (a p : Point) := ∃ t : Nat, 0<t ∧ a.1=p.1+10*t ∧ a.2=p.2+10*t

def Unique (n : Nat) (f : Field) (s : Point → Prop) :=
  ∀ a ∈ plus n f, s a → ∀ p ∈ plus n f, s p → ¬later a p

def credit (n : Nat) (f : Field) (p : Point) := ∃ a ∈ minus n f, later a p

def zone (n : Nat) (p : Point) :=
  (10≤p.1 ∧ 2*p.1+50≤n) ∧ (10≤p.2 ∧ 2*p.2+50≤n)

theorem zone_mem {n : Nat} {p : Point} (h : zone n p) : p ∈ cells n := by
  unfold zone at h
  rw [cells_mem]
  omega

theorem inner {n : Nat} {p : Point} (h : NW n p) : zone n p := by
  unfold NW at h
  unfold zone
  omega

theorem overlap {i j k n N : Nat} {a p : Point} (big : n+20*k+1≤N)
    (li : i<4*k) (lj : j<4*k) (ma : zone n a) (mp : zone n p)
    (eq : slot n N i a = slot n N j p) :
    east i = east j ∧ south i = south j ∧ a.1+10*(i/4)=p.1+10*(j/4) ∧ a.2+10*(i/4)=p.2+10*(j/4) := by
  unfold slot at eq
  rw [img (zone_mem ma),img (zone_mem mp)] at eq
  unfold zone at ma mp
  have axis (x y : Nat) (g t : Bool) (hx : 2*x+50≤N) (hy : 2*y+50≤N)
      (h : (if g then N-1-x else x) = if t then N-1-y else y) : g=t ∧ x=y := by
    cases g <;> cases t <;> simp at h ⊢ <;> omega
  have c := axis (a.1+10*(i/4)) (p.1+10*(j/4)) (east i) (east j)
    (by omega) (by omega) (congrArg Prod.fst eq)
  have w := axis (a.2+10*(i/4)) (p.2+10*(j/4)) (south i) (south j)
    (by omega) (by omega) (congrArg Prod.snd eq)
  exact ⟨c.1,w.1,c.2,w.2⟩

theorem coincide {i j k n N : Nat} {a p : Point} (big : n+20*k+1≤N)
    (li : i<4*k) (lj : j<4*k) (ma : NW n a) (mp : NW n p)
    (eq : slot n N i a = slot n N j p) :
    east i = east j ∧ south i = south j ∧ a.1+10*(i/4)=p.1+10*(j/4) ∧ a.2+10*(i/4)=p.2+10*(j/4) :=
  overlap big li lj (inner ma) (inner mp) eq

theorem slot_eq {n N i j : Nat} {a p : Point} (ma : a ∈ cells n) (mp : p ∈ cells n)
    (e : east i = east j) (v : south i = south j)
    (x : a.1+10*(i/4)=p.1+10*(j/4)) (y : a.2+10*(i/4)=p.2+10*(j/4)) :
    slot n N i a = slot n N j p := by
  unfold slot
  rw [img ma,img mp,e,v,x,y]

end GuardStrips.SquareHall.Fold
