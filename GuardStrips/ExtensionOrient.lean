import GuardStrips.ExtensionJoined

/-! Orient the square so the pair of added sites is horizontal.
We transpose only the ordinary square, before the extension. -/
namespace GuardStrips.Extension
open Rings
variable {n : Nat} {f : Field}

def turn (f : Field) : Field := fun x y => f y x

theorem turn_legal (hf : legal n f) : legal n (turn f) := by
  have p (i j : Nat) : pad (turn f) n i j = pad f n j i := by
    unfold pad turn
    simp only [show (i=0 ∨ n<i ∨ j=0 ∨ n<j) = (j=0 ∨ n<j ∨ i=0 ∨ n<i) by apply propext; omega]
  intro x y hx hy
  have e := hf y x hy hx
  have r : around (window (turn f) n x y) = around (window f n y x) := by
    simp only [around,window,p]; omega
  rwa [r,Nat.mul_comm (span n x)]

private theorem sum_additive (n : Nat) (g h : Nat → Nat) :
    Rigid.sum n (fun i => g i + h i) = Rigid.sum n g + Rigid.sum n h := by
  unfold Rigid.sum
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih]; omega

private theorem swap_sum (m n : Nat) (g : Field) :
    Rigid.total m n g = Rigid.total n m (turn g) := by
  have last (k : Nat) (h : Nat → Nat) :
      Rigid.sum (k+1) h = Rigid.sum k h + h k := by simp [Rigid.sum,List.range_succ]
  unfold Rigid.total
  induction m with
  | zero =>
    have zr (k : Nat) : Rigid.sum k (fun _ => 0) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [last,ih]
    exact (zr n).symm
  | succ m ih =>
    rw [last,ih]
    simp only [last m,sum_additive]
    rfl

theorem turn_total (n : Nat) (f : Field) : total n (turn f) = total n f :=
  swap_sum n n f

theorem oriented (hn : 2 ≤ n) (hf : legal n f) :
    ∃ g, legal n g ∧ total n g = total n f ∧ Choice n g false := by
  obtain ⟨a,ha⟩ := choose_corner hn hf
  cases a
  · exact ⟨f,hf,rfl,ha⟩
  refine ⟨turn f,turn_legal hf,turn_total n f,by simp,?_⟩
  intro _
  have e := ha.1 rfl
  have p (i j : Nat) : old n (turn f) i j = old n f j i := by
    unfold old pad turn
    simp only [show (idx n i=0 ∨ n<idx n i ∨ idx n j=0 ∨ n<idx n j) =
        (idx n j=0 ∨ n<idx n j ∨ idx n i=0 ∨ n<idx n i) by apply propext; omega]
  simp only [box,triple,p] at *
  omega

end GuardStrips.Extension
