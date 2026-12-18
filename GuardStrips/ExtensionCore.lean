import GuardStrips.RingLocal
import GuardStrips.RigidWindow

/-!
A two-line periodic extension of an ordinary square. In each direction
residues 1,...,n represent the original board; residues n+1 and 0
separate consecutive copies. Outside each side we add a row of
alternating occupied sites and its partner. The crossing squares stay
empty. The old board uses column,row and the new grid uses row,column.
-/
namespace GuardStrips.Extension
open Rings

variable {n x y : Nat} {f : Field}

def idx (n i : Nat) := i % (n+2)

def core (n i : Nat) := if idx n i = 0 ∨ n < idx n i then 0 else 1

def gap (n i : Nat) := 1 - core n i

def mark (n i : Nat) := if idx n i ≤ n then idx n i % 2 else 0

def old (n : Nat) (f : Field) (x y : Nat) := pad f n (idx n x) (idx n y)

def extend (n : Nat) (f : Field) : Rigid.Grid := fun i j =>
  old n f j i + gap n j * mark n i + mark n j * gap n i

theorem px (n : Nat) (f : Field) : Rigid.PX (extend n f) (n+2) := by
  intro i j
  simp only [extend,old,gap,core,mark,idx,Nat.add_mod_right]
  rfl

theorem py (n : Nat) (f : Field) : Rigid.PY (extend n f) (n+2) := by
  intro i j
  simp only [extend,old,gap,core,mark,idx,Nat.add_mod_right]
  rfl

theorem binary (hf : legal n f) : Rigid.Binary (extend n f) := by
  intro i j
  unfold extend old gap core mark pad
  by_cases hi : idx n i = 0 ∨ n < idx n i
  · rcases hi with hi | hi
    · simp [hi]
      split <;> omega
    · simp [hi, Nat.not_le.mpr hi]
      split <;> omega
  by_cases hj : idx n j = 0 ∨ n < idx n j
  · rcases hj with hj | hj
    · simp [hj]
      split <;> omega
    · simp [hj, Nat.not_le.mpr hj]
      split <;> omega
  have e := hf (idx n j - 1) (idx n i - 1) (by omega) (by omega)
  simp only [ite_eq_right hi,ite_eq_right hj,ite_eq_right
    (show ¬(idx n j = 0 ∨ n < idx n j ∨ idx n i = 0 ∨ n < idx n i) by omega)]
  simp
  omega

def triple (a : Nat → Nat) (x : Nat) := a x + a (x+1) + a (x+2)

def box (a : Field) (x y : Nat) :=
  triple (fun i => triple (a i) y) x

theorem prod_box (a b : Nat → Nat) (x y : Nat) :
    box (fun i j => a i * b j) x y = triple a x * triple b y := by
  simp only [box,triple,Nat.add_mul,Nat.mul_add]
  omega

theorem add_box (a b : Field) (x y : Nat) :
    box (fun i j => a i j + b i j) x y = box a x y + box b x y := by
  simp only [box,triple]
  omega

def mass (n : Nat) (f : Field) (x y : Nat) :=
  box (fun j i => extend n f i j) x y

theorem mass_eq (n : Nat) (f : Field) (x y : Nat) :
    mass n f x y = box (old n f) x y +
      triple (gap n) x * triple (mark n) y +
      triple (mark n) x * triple (gap n) y := by
  unfold mass extend
  rw [add_box _ (fun j i => mark n j * gap n i),
    add_box (old n f) (fun j i => gap n j * mark n i), prod_box, prod_box]

theorem old_one (hf : legal n f) (x y : Nat) :
    old n f x y ≤ core n x * core n y := by
  unfold old pad core
  split
  · omega
  · rename_i h
    rw [ite_eq_right (show ¬(idx n x = 0 ∨ n < idx n x) by omega),
        ite_eq_right (show ¬(idx n y = 0 ∨ n < idx n y) by omega)]
    have e := hf (idx n x-1) (idx n y-1) (by omega) (by omega)
    omega

theorem old_bound (hf : legal n f) (x y : Nat) :
    box (old n f) x y ≤ triple (core n) x * triple (core n) y := by
  rw [← prod_box]
  simp only [box,triple]
  repeat' first | apply Nat.add_le_add | exact old_one hf _ _

theorem old_exact (hx : x < n) (hy : y < n) :
    box (old n f) x y = around (window f n x y) + f x y := by
  have t : pad f n (x+1) (y+1) = f x y := by
    unfold pad
    rw [ite_eq_right (by omega)]
    rfl
  simp only [box,triple,old,idx,around,window,Nat.add_zero,
    Nat.mod_eq_of_lt (show x < n+2 by omega),
    Nat.mod_eq_of_lt (show x+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show x+2 < n+2 by omega),
    Nat.mod_eq_of_lt (show y < n+2 by omega),
    Nat.mod_eq_of_lt (show y+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show y+2 < n+2 by omega),t]
  omega

theorem middle_old (hx : x < n) :
    gap n (x+1) = 0 ∧ mark n (x+1) = (x+1)%2 ∧ idx n (x+1) = x+1 := by
  simp [gap,core,mark,idx,Nat.mod_eq_of_lt (show x+1 < n+2 by omega),
    show x+1 ≤ n by omega,show ¬ n < x+1 by omega]

theorem middle_new (hx : n ≤ x) (lx : x < n+2) :
    gap n (x+1) = 1 ∧ mark n (x+1) = 0 ∧ core n (x+1) = 0 := by
  rcases (show n = x ∨ x = n+1 by omega) with rfl | rfl
  · simp [gap,core,mark,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),show ¬n+1 ≤ n by omega]
  · simp [gap,core,mark,idx]

theorem old_triple (hn : 2 ≤ n) (hx : x < n) :
    triple (core n) x = span n x ∧ triple (gap n) x = 3 - span n x ∧
    (span n x = 2 ∨ span n x = 3) ∧ triple (mark n) x ≤ span n x - 1 ∧
    (mark n (x+1) = 1 → triple (mark n) x = 1) := by
  simp only [triple,gap,core,mark,idx,span,
    Nat.mod_eq_of_lt (show x < n+2 by omega),
    Nat.mod_eq_of_lt (show x+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show x+2 < n+2 by omega)]
  repeat' first | omega | split

theorem new_triple (hn : 2 ≤ n) (hx : n ≤ x) (lx : x < n+2) :
    triple (core n) x = 1 ∧ triple (gap n) x = 2 ∧ triple (mark n) x ≤ 1 := by
  rcases (show n = x ∨ x = n+1 by omega) with rfl | rfl
  · simp [triple,gap,core,mark,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
      Nat.mod_eq_of_lt (show n < n+2 by omega),show n ≠ 0 by omega,show ¬n+1 ≤ n by omega]
    omega
  · simp [triple,gap,core,mark,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
      show ¬n+1 ≤ n by omega,show 1 ≤ n by omega,
      show ¬ n < 1 by omega,show (n+1+2)%(n+2) = 1 by
        rw [show n+1+2 = 1+(n+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]]

end GuardStrips.Extension
