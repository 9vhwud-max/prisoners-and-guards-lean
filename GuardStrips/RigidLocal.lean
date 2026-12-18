import GuardStrips.RigidTables
import Std

/-!
# A local certificate for periodic degree-four kings

This module independently enumerates the windows. The only imported data
from Cabrera are two packed integer potentials, with no assumed properties.
A window is cut out of the infinite lattice. The rule for such a fragment
is at most four occupied neighbours, including at edges of the fragment.
It is NOT the half-of-an-actual-degree rule for a standalone board.
-/
namespace GuardStrips.Rigid

/-- Rows are in reading order; bit zero is the leftmost column. -/
structure Tile where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Sum of the five cells in the row. -/
def pc (a : Nat) : Nat :=
  a%2 + a/2%2 + a/4%2 + a/8%2 + a/16%2

def bit (a i : Nat) := (a / 2^i) % 2

/-- Four-row window. Occupied centres must have a *closed* count at most 5. -/
def rowTest (a b c : Nat) : Bool :=
  (List.range 5).all fun i =>
    let m := (7 <<< i) >>> 1
    bit b i == 0 || decide (pc (a &&& m) + pc (b &&& m) + pc (c &&& m) ≤ 5)

private def tests : Array Bool := Array.ofFn (n := 32768) fun i =>
  rowTest (i.val/1024) (i.val/32%32) (i.val%32)

def rowOK (a b c : Nat) := tests[1024*a+32*b+c]?.getD false

theorem row_meaning {a b c : Nat} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    rowOK a b c = rowTest a b c := by
  have h : 1024*a+32*b+c < 32768 := by omega
  simp [rowOK, tests, h, show (1024*a+32*b+c)/1024 = a by omega,
    show (1024*a+32*b+c)/32%32 = b by omega,
    show (1024*a+32*b+c)%32 = c by omega]

def checked (t : Tile) : Bool :=
  rowOK 0 t.a t.b && rowOK t.a t.b t.c &&
  rowOK t.b t.c t.d && rowOK t.c t.d 0

def Valid (t : Tile) : Prop :=
  t.a < 32 ∧ t.b < 32 ∧ t.c < 32 ∧ t.d < 32 ∧ checked t = true

-- Cache the packed digits by their first two rows.
private def fs : Array Nat := Array.ofFn (n := 256)
  fun i => (ftab >>> (2304*i.val)) % (2^2304)
private def gs : Array Nat := Array.ofFn (n := 1024)
  fun i => (gtab >>> (288*i.val)) % (2^288)

def F (a b c d : Nat) : Nat :=
  (fs[a+16*b]?.getD 0 >>> (9*(c+16*d))) % 512

def G (a b c : Nat) : Nat :=
  (gs[a+32*b]?.getD 0 >>> (9*c)) % 512

def cells (t : Tile) := pc t.a + pc t.b + pc t.c + pc t.d

def left (t : Tile) := F (t.a%16) (t.b%16) (t.c%16) (t.d%16)
def right (t : Tile) := F (t.a/2) (t.b/2) (t.c/2) (t.d/2)
def top (t : Tile) := G t.a t.b t.c
def bottom (t : Tile) := G t.b t.c t.d

def lhs (t : Tile) := 52*cells t + left t + top t
def rhs (t : Tile) := 624 + right t + bottom t
def slack (t : Tile) := rhs t - lhs t

def fullCheck : Bool :=
  (List.range 32).all fun a =>
  (List.range 32).all fun b =>
  (List.range 32).all fun c =>
  (List.range 32).all fun d =>
    let t : Tile := ⟨a,b,c,d⟩
    !checked t || decide (lhs t ≤ rhs t)

theorem finite_check : fullCheck = true := by native_decide

theorem local_bound (t : Tile) (h : Valid t) : lhs t ≤ rhs t := by
  obtain ⟨ha,hb,hc,hd,ok⟩ := h
  have pass := finite_check
  simp only [fullCheck, List.all_eq_true, List.mem_range] at pass
  simpa [ok] using pass t.a ha t.b hb t.c hc t.d hd

end GuardStrips.Rigid
