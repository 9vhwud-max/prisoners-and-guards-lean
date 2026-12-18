import GuardStrips.Pressure

/-! # Checking the pressure tables

Only legal windows of cost below 52 need enumeration. First fix four
rows, then, only for a low-cost start, try the fifth row and check
all three remaining subwindows. For larger cost, field bounds suffice.
-/
namespace GuardStrips.Pressure
open Rigid
set_option maxHeartbeats 1500000

def low (t : Tile) := checked t && decide (sym t < 52)

def column (a b c d e k : Nat) :=
  bit a k + 2*bit b k + 4*bit c k + 8*bit d k + 16*bit e k

def across (a b c d e k : Nat) : Tile :=
  ⟨column a b c d e k,column a b c d e (k+1),
   column a b c d e (k+2),column a b c d e (k+3)⟩

def pass (P : Certificate) (t b l r : Tile) : Bool :=
  let w : Int := ↑(sym t + sym b + (sym l + sym r))
  decide (-(3857*w) ≤ P.a r - P.a l + P.b b - P.b t ∧
    P.a r - P.a l + P.b b - P.b t ≤ 3857*w ∧
    P.a l + P.a t ≤ P.c r - P.c l + P.d b - P.d t + 1798*w)

def run (P : Certificate) : Bool :=
  (List.range 32).all fun a =>
  (List.range 32).all fun b =>
  (List.range 32).all fun c =>
  (List.range 32).all fun d =>
    let top : Tile := ⟨a,b,c,d⟩
    !low top || (List.range 32).all fun e =>
      let bot : Tile := ⟨b,c,d,e⟩
      let l := across a b c d e 0
      let r := across a b c d e 1
      !low bot || !low l || !low r || pass P top bot l r

variable {P : Certificate} {g : Grid}

private theorem column_eq (bin : Binary g) (i j k : Nat) (hk : k ≤ 4) :
    column (mask g i j) (mask g (i+1) j) (mask g (i+2) j)
      (mask g (i+3) j) (mask g (i+4) j) k = mask (trans g) (j+k) i := by
  have get (x : Nat) : bit (mask g x j) k = g x (j+k) := by
    have := bin x j
    have := bin x (j+1)
    have := bin x (j+2)
    have := bin x (j+3)
    have := bin x (j+4)
    have v : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases v with rfl|rfl|rfl|rfl|rfl <;> simp only [bit,mask,Nat.reducePow,Nat.add_zero] <;> omega
  simp only [column,get]
  rfl

private theorem across_eq (bin : Binary g) (i j k : Nat) (hk : k ≤ 1) :
    across (mask g i j) (mask g (i+1) j) (mask g (i+2) j)
      (mask g (i+3) j) (mask g (i+4) j) k = window (trans g) (j+k) i := by
  unfold across window
  rw [column_eq bin _ _ k (by omega),column_eq bin _ _ (k+1) (by omega),
    column_eq bin _ _ (k+2) (by omega),column_eq bin _ _ (k+3) (by omega)]
  simp only [Nat.add_assoc]

def Precise (P : Certificate) (g : Grid) (i j : Nat) : Prop :=
  -(3857*(cost g i j : Int)) ≤ div (A P g) (B P g) i j ∧
  div (A P g) (B P g) i j ≤ 3857*(cost g i j : Int) ∧
  A P g i j + A P (trans g) j i ≤
    div (C P g) (D P g) i j + 1798*(cost g i j : Int)

private theorem low_pass (test : run P = true) (bin : Binary g) (ok : Law g)
    (flip : Law (trans g)) (i j : Nat) (z : cost g i j < 52) :
    Precise P g i j := by
  unfold cost halfCost at z
  have start : low (window g i j) = true :=
    Bool.and_eq_true_iff.mpr ⟨(ok i j).2.2.2.2,decide_eq_true (by omega)⟩
  have finish : low (window g (i+1) j) = true :=
    Bool.and_eq_true_iff.mpr ⟨(ok _ _).2.2.2.2,decide_eq_true (by omega)⟩
  have l : low (window (trans g) j i) = true :=
    Bool.and_eq_true_iff.mpr ⟨(flip _ _).2.2.2.2,decide_eq_true (by omega)⟩
  have r : low (window (trans g) (j+1) i) = true :=
    Bool.and_eq_true_iff.mpr ⟨(flip _ _).2.2.2.2,decide_eq_true (by omega)⟩
  simp only [run,List.all_eq_true,List.mem_range] at test
  specialize test _ (mask_info bin i j).1 _ (mask_info bin (i+1) j).1
    _ (mask_info bin (i+2) j).1 _ (mask_info bin (i+3) j).1
  unfold window at start
  simp only [start,Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range] at test
  specialize test _ (mask_info bin (i+4) j).1
  rw [across_eq bin _ _ 0 (by decide),across_eq bin _ _ 1 (by decide),Nat.add_zero] at test
  change (!low (window g (i+1) j) || !low (window (trans g) j i) ||
    !low (window (trans g) (j+1) i) || pass P (window g i j) (window g (i+1) j)
      (window (trans g) j i) (window (trans g) (j+1) i)) = true at test
  simp only [finish,l,r,Bool.not_true,Bool.false_or,pass,decide_eq_true_eq] at test
  exact test

def Bounded (P : Certificate) : Prop :=
  ∀ t, (-(P.M : Int) ≤ P.a t ∧ P.a t ≤ P.M) ∧
    (-(P.M : Int) ≤ P.b t ∧ P.b t ≤ P.M) ∧
    (-(P.M : Int) ≤ P.c t ∧ P.c t ≤ P.M) ∧
    (-(P.M : Int) ≤ P.d t ∧ P.d t ≤ P.M)

theorem of_run (hm : P.M = 15428) (bounded : Bounded P) (test : run P = true)
    (bin : Binary g) (ok : Law g) (flip : Law (trans g)) (i j : Nat) :
    Precise P g i j := by
  by_cases small : cost g i j < 52
  · exact low_pass test bin ok flip i j small
  have := bounded (window (trans g) (j+1) i)
  have := bounded (window (trans g) j i)
  have := bounded (window g (i+1) j)
  have := bounded (window g i j)
  unfold Precise div A B C D
  rw [show trans (trans g) = g by rfl]
  omega

end GuardStrips.Pressure
