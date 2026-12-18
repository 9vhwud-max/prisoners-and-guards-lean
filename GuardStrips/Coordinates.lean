import GuardStrips.Sharp

/-! Read a square list of column masks as a sequence of horizontal rows.
This is the converse of the score-preserving bridge in Sharp.lean. -/
namespace GuardStrips.Rings

variable {n : Nat} {b : Board n}

private def rowOf (b : Board n) (y : Nat) : Col n :=
  b[y]?.getD ⟨0, Nat.pow_pos (by decide)⟩

def coordinates (b : Board n) : Field :=
  fun x y => ((rowOf b y).val.testBit x).toNat

private theorem count_bits (c : Col n) (xs : List Nat) :
    xs.countP c.val.testBit = (xs.map fun i => (c.val.testBit i).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.countP_cons, ih]
    cases hi : c.val.testBit i <;> simp [hi, Nat.add_comm]

private theorem row_score (b : Board n) (ys : List Nat) :
    score (ys.map (rowOf b)) =
      (ys.map fun y => ((List.range n).map fun x => coordinates b x y).sum).sum := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.map_cons, score, ih, pop, count_bits]
    rfl

theorem coordinates_total (len : b.length = n) : total n (coordinates b) = score b := by
  have eq : (List.range n).map (rowOf b) = b := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hb
      simp [rowOf, List.getElem?_eq_getElem hb]
  unfold total
  rw [← row_score, eq]

private theorem checked_at (xs : Board n) (c : Option (Col n)) (ok : checkFrom c xs)
    (y : Nat) (hy : y < xs.length) :
    good xs[y+1]? xs[y] (if y = 0 then c else xs[y-1]?) = true := by
  induction xs generalizing c y with
  | nil => simp at hy
  | cons d xs ih =>
    rw [checkFrom] at ok
    cases y with
    | zero => simpa [List.head?_eq_getElem?] using ok.1
    | succ y =>
      have prev := ih (some d) ok.2 y (by simpa using hy)
      cases y <;> simpa using prev

theorem coordinates_legal (ok : Valid n b) : legal n (coordinates b) := by
  intro x y hx hy
  have len := ok.1
  have yb : y < b.length := by omega
  have row (i : Nat) (hi : i < n) : b[i]? = some (rowOf b i) := by
    simp [rowOf, List.getElem?_eq_getElem (show i < b.length by omega)]
  have middle : b[y] = rowOf b y := by simp [rowOf, List.getElem?_eq_getElem yb]
  have next : b[y+1]? = if y+1 < n then some (rowOf b (y+1)) else none := by
    split
    · exact row _ ‹_›
    · apply List.getElem?_eq_none; omega
  have prev : (if y = 0 then none else b[y-1]?) =
      if y = 0 then none else some (rowOf b (y-1)) := by
    split
    · rfl
    · apply row; omega
  have h := checked_at b none ok.2 y yb
  rw [middle, next, prev] at h
  have cols : (if y+1 < n then some (rowOf b (y+1)) else none).toList ++
      [rowOf b y] ++ (if y = 0 then none else some (rowOf b (y-1))).toList =
      ((rows n y).map (rowOf b)).reverse := by
    unfold rows
    split <;> split <;> rfl
  unfold good at h
  rw [List.all_eq_true] at h
  specialize h x (List.mem_range.mpr hx)
  simp only [cols, List.length_reverse, List.length_map, rows_length,
    List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def] at h
  have cnt : ((rows n y).map fun j => (rows n x).countP (rowOf b j).val.testBit) =
      (rows n y).map fun j => ((rows n x).map fun i => coordinates b i j).sum :=
    List.map_congr_left fun j _ => count_bits (rowOf b j) _
  rw [cnt, square_window hx hy] at h
  cases bit : (rowOf b y).val.testBit x with
  | false => exact .inl (by simp [coordinates, bit])
  | true =>
    have one : coordinates b x y = 1 := by simp [coordinates, bit]
    refine .inr ⟨one, ?_⟩
    simp [bit, one] at h
    omega

/-- Every valid square in the strip model has a coordinate realisation
with the same number of prisoners, including the empty square. -/
theorem valid_to_legal (ok : Valid n b) :
    ∃ f : Field, legal n f ∧ total n f = score b :=
  ⟨coordinates b, coordinates_legal ok, coordinates_total ok.1⟩

end GuardStrips.Rings
