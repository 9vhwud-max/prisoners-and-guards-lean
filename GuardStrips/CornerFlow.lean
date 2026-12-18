import GuardStrips.CornerCrop
import GuardStrips.RigidLocal

/-! # Integer obstruction to a tight translation-invariant window potential

A word encodes a five-by-five picture in row-major order, top-left
bit first, least significant bit first. P and N are the positive and
negative supports of an integer circulation. Only the negative support
must be tight. Every negative window is read from the actual repaired
board of side 128, well inside one regular NW quadrant.
-/
namespace GuardStrips.CornerDual
open Rigid

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def P : List Nat :=
  [30602429,6203743,8174895,11381620,11392703,11874257,15301214,16439264,19876802,24456160,
   26715641,27359925,29487860,31554229,3102398,4087447,6199210,6204763,9938417,10845247,
   11890357,21735775,21746408,22213962,31828350,32045418,32077918,32844769,8902335,10877502,
   12535755,16039487,18820427,18852191,19860437,22730216,23006165,24796490,30135036,9947114,
   16006837,16438959,22723855,22739038,24395445,24796431,28667543,30602571,30602602,32151466,
   10876093,11361943,11391738,16317770,21733877,22520309,24980311,27618036,28037866,28991306,
   30780277,31554213,3101885,6203773,8902325,12490667,21752154,32167874,32571202,33360853,
   30748581,2091102,11503610]

def N : List Nat :=
  [10876990,15301206,2059358,32078430,24796823,4086941,30602413,30586549,16051893,28408501,
   5691071,10344127,19876554,29487844,21746420,21746428,16039215,8174907,32069962,24278346,
   28667211,19605855,31521634,5155167,11381610,26716021,11381118,30118826,6198709,28651457,
   19876818,32345045,12519387,14342112,23407584,9938409,9938425]

def source : List (Nat × Nat) :=
  [(14,13),(21,20),(24,20),(16,18),(13,16),(23,20),(20,20),(20,18),(22,18),(24,18),
   (20,17),(22,17),(21,19),(23,21),(13,17),(13,15),(12,16),(22,20),(21,18),(23,18),
   (14,16),(21,17),(24,21),(23,17),(14,17),(22,19),(14,15),(23,19),(20,19),(14,14),
   (16,17),(24,19),(14,12),(20,16),(21,16),(12,17),(12,15)]

/-- The first and last four rows as ordinary Rigid tiles. -/
def tile (z : Nat) : Tile := ⟨z%32,z/32%32,z/1024%32,z/32768%32⟩

def Valid (z : Nat) := z < 33554432 ∧ Rigid.Valid (tile z) ∧ Rigid.Valid (tile (z/32))

def top (z : Nat) := z%1048576
def bottom (z : Nat) := z/32

def col (z : Nat) :=
  z%16 + 16*(z/32%16 + 16*(z/1024%16 + 16*(z/32768%16 + 16*(z/1048576%16))))

def left (z : Nat) := col z
def right (z : Nat) := col (z/2)
def cells4 (z : Nat) := cells (tile z)
def cells5 (z : Nat) := cells4 z + pc (z/1048576%32)

def nw (p : Nat × Nat) : Nat :=
  let a := fun i => mask (fun y x => SquareHall.reference 128 x y) (p.2+i) p.1
  a 0 + 32*(a 1 + 32*(a 2 + 32*(a 3 + 32*a 4)))

theorem source_size : source.length = 37 := by decide

theorem source_inside : ∀ p ∈ source, 12 ≤ p.1 ∧ p.1 ≤ 24 ∧ 12 ≤ p.2 ∧ p.2 ≤ 21 := by
  decide +kernel

theorem source_exact : source.map nw = N := by decide +kernel

private def quick (t : Tile) :=
  rowTest 0 t.a t.b && rowTest t.a t.b t.c &&
  rowTest t.b t.c t.d && rowTest t.c t.d 0

private theorem quick_ok (z : Nat) (h : quick (tile z) = true) : Rigid.Valid (tile z) := by
  have a : (tile z).a < 32 := Nat.mod_lt _ (by decide)
  have b : (tile z).b < 32 := Nat.mod_lt _ (by decide)
  have c : (tile z).c < 32 := Nat.mod_lt _ (by decide)
  have d : (tile z).d < 32 := Nat.mod_lt _ (by decide)
  refine ⟨a,b,c,d,?_⟩
  rw [checked,row_meaning (by decide) a b,row_meaning a b c,
    row_meaning b c d,row_meaning c d (by decide)]
  exact h

theorem valid : ∀ z ∈ P ++ N, Valid z := by
  have h : (P ++ N).all (fun z => decide (z < 33554432) && quick (tile z) &&
      quick (tile (z/32))) = true := by decide +kernel
  intro z hz
  have a := List.all_eq_true.mp h z hz
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1,quick_ok _ a.1.2,quick_ok _ a.2⟩

theorem populations :
    P.length = 73 ∧ N.length = 37 ∧
    (P.map cells5).sum = 1090 ∧ (N.map cells5).sum = 540 ∧
    (P.map cells4).sum = 874 ∧ (N.map cells4).sum = 434 := by decide +kernel

private def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::put x ys

private theorem put_perm (x : Nat) (ys : List Nat) : (put x ys).Perm (x::ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

private def sort (xs : List Nat) := xs.foldr put []

private theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (put_perm x (sort xs)).trans (ih.cons x)

private theorem perm (l r : List Nat) (e : sort l = sort r) : l.Perm r := by
  have h := sort_perm l
  rw [e] at h
  exact h.symm.trans (sort_perm r)

theorem horizontal : (P.map left ++ N.map right).Perm (P.map right ++ N.map left) := by
  apply perm
  decide +kernel

theorem vertical : (P.map top ++ N.map bottom).Perm (P.map bottom ++ N.map top) := by
  apply perm
  decide +kernel

end GuardStrips.CornerDual
