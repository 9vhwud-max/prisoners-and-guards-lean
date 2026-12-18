import GuardStrips.Capacity
import GuardStrips.ExtensionLaw
import GuardStrips.RigidSum

/-! An unconditional finite upper bound for ordinary square boards.
The exact population of one (n+2)-periodic cell of the enlarged board,
combined with telescoping the periodic window certificate, yields the
upper estimate directly over the natural numbers. -/

namespace GuardStrips.Extension
open Rings
variable {n x y : Nat} {f : Field}

private theorem ends (n : Nat) (g : Nat → Nat) :
    Rigid.sum (n+2) g = g 0 + Rigid.sum n (fun i => g (i+1)) + g (n+1) := by
  unfold Rigid.sum
  rw [List.range_succ, List.range_succ_eq_map]
  simp [Function.comp_def, Nat.add_assoc]

private theorem sum_ext {g h : Nat → Nat} (e : ∀ i, i < n → g i = h i) :
    Rigid.sum n g = Rigid.sum n h := by
  unfold Rigid.sum
  rw [List.map_congr_left (g := h) (fun i hi => e i (List.mem_range.mp hi))]

private theorem add (n : Nat) (g h : Nat → Nat) :
    Rigid.sum n (fun i => g i + h i) = Rigid.sum n g + Rigid.sum n h := by
  unfold Rigid.sum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    simp only [List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    omega

private theorem alternate (n : Nat) :
    Rigid.sum n (fun i => (i+1)%2) = (n+1)/2 := by
  unfold Rigid.sum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    simp only [List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    omega

theorem gap_info (hx : x = 0 ∨ x = n+1) : core n x = 0 ∧ gap n x = 1 ∧ mark n x = 0 := by
  rcases hx with rfl | rfl
  · simp [core,gap,mark,idx]
  · simp [core,gap,mark,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
          show ¬ n+1 ≤ n by omega]

theorem gap_row (hf : legal n f) (hy : y = 0 ∨ y = n+1) (j : Nat) :
    extend n f y j = mark n j := by
  obtain ⟨a,b,c⟩ := gap_info hy
  have e := old_one hf j y
  rw [a,Nat.mul_zero] at e
  simp [extend,b,c,show old n f j y = 0 by omega]

theorem gap_col (hf : legal n f) (hx : x = 0 ∨ x = n+1) (i : Nat) :
    extend n f i x = mark n i := by
  obtain ⟨a,b,c⟩ := gap_info hx
  have e := old_one hf x i
  rw [a,Nat.zero_mul] at e
  simp [extend,b,c,show old n f x i = 0 by omega]

theorem original_cell (f : Field) (hx : x < n) (hy : y < n) :
    extend n f (y+1) (x+1) = f x y := by
  have u := middle_old hx
  have v := middle_old hy
  simp only [extend,old,u.1,v.1,u.2.2,v.2.2,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  unfold pad
  rw [ite_eq_right (by omega)]
  rfl

theorem mark_count (n : Nat) : Rigid.sum (n+2) (mark n) = (n+1)/2 := by
  rw [ends, (gap_info (n := n) (.inl rfl)).2.2, (gap_info (n := n) (.inr rfl)).2.2,
      Nat.add_zero, Nat.zero_add, ← alternate]
  exact sum_ext fun _ h => (middle_old h).2.1

theorem row_count (hf : legal n f) (hy : y < n) :
    Rigid.sum (n+2) (extend n f (y+1)) =
      Rigid.sum n (fun x => f x y) + (y+1)%2 + (y+1)%2 := by
  rw [ends,gap_col hf (.inl rfl),gap_col hf (.inr rfl),(middle_old hy).2.1,
      sum_ext (h := fun x => f x y) (n := n) (g := fun x => extend n f (y+1) (x+1))
        (fun _ hx => original_cell f hx hy)]
  omega

/-- Count all four alternating arms, excluding their vacant intersections. -/
theorem extend_count (hf : legal n f) :
    Rigid.total (n+2) (n+2) (extend n f) = total n f + 4*((n+1)/2) := by
  unfold Rigid.total
  rw [ends,show extend n f 0 = mark n from funext (gap_row hf (.inl rfl)),
    show extend n f (n+1) = mark n from funext (gap_row hf (.inr rfl)),mark_count]
  have inner := sum_ext (n := n)
    (g := fun y => Rigid.sum (n+2) (extend n f (y+1))) (fun _ hy => row_count hf hy)
  rw [inner,add,add,alternate]
  have t : Rigid.sum n (fun y => Rigid.sum n (fun x => f x y)) = total n f := rfl
  rw [t]
  omega

theorem extension_bound (hn : 2 ≤ n) (hf : legal n f) :
    5*(total n f + 4*((n+1)/2)) ≤ 3*((n+2)*(n+2)) := by
  rw [← extend_count hf]
  exact Rigid.density_upper (binary hf) (law hn hf) (px n f) (py n f)

/-- Tight accounting at both parities, not an assertion of optimality
of the coefficient 2/5. -/
theorem square_upper (n : Nat) (hn : 2 ≤ n) :
    5 * Digits.square n + 10*(n%2) ≤ 3*n^2 + 2*n + 12 := by
  obtain ⟨f,hf,eq⟩ := (exact_square n (by omega)).2
  have h := extension_bound hn hf
  rw [eq,Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at h
  rw [Nat.pow_two]
  omega

end GuardStrips.Extension
