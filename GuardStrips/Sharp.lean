import GuardStrips.Seven
import GuardStrips.RingLocal

/-! Bridge the coordinate and strip models by taking each row as a column.
Order the resulting masks by increasing y, so the left neighbour in the
strip is the next row of the square. -/
namespace GuardStrips.Rings

variable {n : Nat} {f : Field}

private def mask (n : Nat) (f : Field) (y : Nat) : Col n :=
  let bits := (List.range n).map fun i => decide (f i y = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

private theorem bit {x : Nat} (hx : x < n) (y : Nat) :
    (mask n f y).val.testBit x = decide (f x y = 1) := by
  change (BitVec.ofBoolListLE ((List.range n).map fun i => decide (f i y = 1))).getLsbD x = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [hx]

private theorem count_mask (ok : legal n f) {y : Nat} (hy : y < n)
    (xs : List Nat) (small : ∀ x ∈ xs, x < n) :
    xs.countP (mask n f y).val.testBit = (xs.map fun x => f x y).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := small i (by simp)
    rw [List.countP_cons, bit hi, ih (fun x hx => small x (by simp [hx]))]
    rcases ok i y hi hy with h | ⟨h, _⟩ <;> simp [h, Nat.add_comm]

private theorem score_mask (ok : legal n f)
    (ys : List Nat) (small : ∀ y ∈ ys, y < n) :
    score (ys.map (mask n f)) =
      (ys.map fun y => ((List.range n).map fun x => f x y).sum).sum := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.map_cons, score, ih (fun y hy => small y (by simp [hy])), pop,
      count_mask ok (small i (by simp)) _ (fun _ hx => List.mem_range.mp hx)]
    simp

private theorem rows_lt {x : Nat} (hx : x < n) : ∀ i ∈ rows n x, i < n := by
  intro i hi
  unfold rows at hi
  split at hi <;> split at hi <;> simp at hi <;> omega

theorem rows_length (n x : Nat) : (rows n x).length = span n x := by
  unfold rows span
  split <;> split <;> rfl

private def triple (f : Field) (n x j : Nat) :=
  pad f n x j + pad f n (x+1) j + pad f n (x+2) j

private theorem triple_sum {x y : Nat} (hx : x < n) (hy : y < n) :
    ((rows n x).map fun i => f i y).sum = triple f n x (y+1) := by
  have left : pad f n x (y+1) = if x = 0 then 0 else f (x-1) y := by
    simp [pad, show ¬n < y+1 by omega, show ¬n < x by omega]
  have middle : pad f n (x+1) (y+1) = f x y := by
    simp [pad, show ¬n < y+1 by omega, show ¬n < x+1 by omega]
  have right : pad f n (x+2) (y+1) = if x+1 < n then f (x+1) y else 0 := by
    simp [pad, show ¬n < y+1 by omega, show (n < x+2) ↔ ¬(x+1 < n) by omega]
    split <;> split <;> first | rfl | omega
  rw [triple, left, middle, right, rows]
  split <;> split <;> simp [Nat.add_assoc]

theorem square_window {x y : Nat} (hx : x < n) (hy : y < n) :
    ((rows n y).map fun j => ((rows n x).map fun i => f i j).sum).sum =
      around (window f n x y) + f x y := by
  have e : ((rows n y).map fun j => ((rows n x).map fun i => f i j).sum) =
      (rows n y).map fun j => triple f n x (j+1) :=
    List.map_congr_left fun j hj => triple_sum hx (rows_lt hy j hj)
  have h : ((rows n y).map fun j => triple f n x (j+1)).sum =
      triple f n x y + triple f n x (y+1) + triple f n x (y+2) := by
    have zero : triple f n x 0 = 0 := by simp [triple, pad]
    have out (j : Nat) (hj : n < j) : triple f n x j = 0 := by simp [triple, pad, hj]
    by_cases a : y = 0 <;> by_cases b : y+1 < n
    · subst y
      simp [rows, show 1 < n by omega, zero]
    · subst y
      simp [rows, show ¬1 < n by omega, zero, out 2 (by omega)]
    · simp [rows, a, b, show y-1+1 = y by omega, Nat.add_assoc]
    · simp [rows, a, b, show y-1+1 = y by omega, out (y+2) (by omega)]
  have center : pad f n (x+1) (y+1) = f x y := by
    simp [pad, show ¬n < x+1 by omega, show ¬n < y+1 by omega]
  rw [e, h]
  simp only [triple, around, window, Nat.add_zero, center]
  omega

private def prev (n : Nat) (f : Field) (y : Nat) :=
  if y = 0 then none else some (mask n f (y-1))

private def nextRow (n : Nat) (f : Field) (y : Nat) :=
  if y+1 < n then some (mask n f (y+1)) else none

private theorem mask_good (ok : legal n f) {y : Nat} (hy : y < n) :
    good (nextRow n f y) (mask n f y) (prev n f y) = true := by
  have cols : (nextRow n f y).toList ++ [mask n f y] ++ (prev n f y).toList =
      ((rows n y).map (mask n f)).reverse := by
    unfold nextRow prev rows
    split <;> split <;> rfl
  unfold good
  rw [List.all_eq_true]
  intro x h
  have hx := List.mem_range.mp h
  simp only [bit hx, cols, List.length_reverse, List.length_map, rows_length,
    List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
  have cnt : ((rows n y).map fun j => (rows n x).countP (mask n f j).val.testBit) =
      (rows n y).map fun j => ((rows n x).map fun i => f i j).sum :=
    List.map_congr_left fun j hj => count_mask ok (rows_lt hy j hj) _ (rows_lt hx)
  rw [cnt, square_window hx hy]
  rcases ok x y hx hy with zero | ⟨one, bound⟩
  · simp [zero]
  · simp [one]
    omega

private theorem mask_valid (ok : legal n f) (m y : Nat) (hy : y+m = n) :
    checkFrom (prev n f y) ((List.range' y m).map (mask n f)) := by
  induction m generalizing y with
  | zero => simp [checkFrom]
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, checkFrom]
    have head : ((List.range' (y+1) m).map (mask n f)).head? = nextRow n f y := by
      cases m with
      | zero => simp [nextRow, show ¬y+1 < n by omega]
      | succ k => simp [nextRow, List.range'_succ, show y+1 < n by omega]
    rw [head]
    refine ⟨mask_good ok (by omega), ?_⟩
    simpa [prev] using ih (y+1) (by omega)

/-- The row masks preserve both legality and the population of a square. -/
theorem legal_to_valid (ok : legal n f) : ∃ b : Board n, Valid n b ∧ score b = total n f := by
  refine ⟨(List.range n).map (mask n f), ⟨by simp, ?_⟩,
    score_mask ok _ (fun _ hi => List.mem_range.mp hi)⟩
  rw [List.range_eq_range']
  exact mask_valid ok n 0 (Nat.zero_add n)

theorem square_seven_upper (ok : legal 7 f) : total 7 f ≤ 28 := by
  obtain ⟨b, valid, eq⟩ := legal_to_valid ok
  rw [← eq]
  exact (height7 7 (by decide)).1 b valid

/-- Measure the additive deficit in fifths of a prisoner. -/
theorem sharp_fifths (d : Nat)
    (bound : ∀ n, 1 ≤ n → ∃ f, legal n f ∧ 3*n^2 ≤ 5*total n f+d) : 7 ≤ d := by
  obtain ⟨f, ok, count⟩ := bound 7 (by decide)
  have upper := square_seven_upper ok
  omega

/-- A uniform deficit p/q with q positive must satisfy p/q ≥ 7/5.
Cross multiplication avoids a dependency on a rational-number library. -/
theorem sharp_fraction (p q : Nat) (_hq : 1 ≤ q)
    (bound : ∀ n, 1 ≤ n → ∃ f, legal n f ∧ 3*n^2*q ≤ 5*total n f*q + 5*p) :
    7*q ≤ 5*p := by
  obtain ⟨f, ok, count⟩ := bound 7 (by decide)
  have upper := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5 (square_seven_upper ok))
  omega

end GuardStrips.Rings
