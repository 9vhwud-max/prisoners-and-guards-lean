import GuardStrips.BulkCut

/-! # Cropping the outer and central margins of a thin diagonal belt

In one orientation there are at most 78 exceptional coordinates.
For each, enumerate at most two intervals of length 2w+1 in the
other coordinate. Duplicates in this upper cover do no harm.
-/
namespace GuardStrips.SquareHall
open Hall

def regular (n : Nat) (p : Point) : Prop :=
  (12 ≤ level n p.1 ∧ 2*level n p.1 + 54 ≤ n) ∧
  (12 ≤ level n p.2 ∧ 2*level n p.2 + 54 ≤ n)

private def badAxes (n : Nat) :=
  List.range 12 ++ ((List.range 12).map fun i => n-1-i) ++
    ((List.range 54).map fun i => n/2-27+i)

private theorem bad_mem {n x : Nat} (hx : x < n)
    (bad : ¬ (12 ≤ level n x ∧ 2*level n x + 54 ≤ n)) :
    x ∈ badAxes n := by
  simp only [badAxes,List.mem_append,List.mem_range,List.mem_map]
  unfold level at bad
  by_cases lo : x < 12
  · exact .inl (.inl lo)
  by_cases hi : n-1-x < 12
  · exact .inl (.inr ⟨n-1-x,hi,by omega⟩)
  exact .inr ⟨x-(n/2-27),by omega,by omega⟩

private def neighbours (n w x : Nat) :=
  let l := (List.range (2*w+1)).map fun i => level n x - w + i
  l ++ l.map fun i => n-1-i

private theorem near_mem {n w x y : Nat} (hy : y < n) (small : gap n (x,y) ≤ w) :
    y ∈ neighbours n w x := by
  let l := (List.range (2*w+1)).map fun i => level n x - w + i
  change (level n x - level n y) + (level n y - level n x) ≤ w at small
  have h : level n y ∈ l :=
    List.mem_map.mpr ⟨level n y - (level n x-w),List.mem_range.mpr (by omega),by omega⟩
  apply List.mem_append.mpr
  by_cases a : y ≤ n-1-y
  · exact .inl (by rwa [show level n y = y by unfold level; omega] at h)
  exact .inr (List.mem_map.mpr ⟨level n y,h,by unfold level; omega⟩)

private def cover (n w : Nat) (xs : List Nat) : List Point :=
  xs.flatMap fun x => (neighbours n w x).map fun y => (x,y)

private theorem cover_len (n w : Nat) (xs : List Nat) :
    (cover n w xs).length = (4*w+2)*xs.length := by
  induction xs with
  | nil => simp [cover]
  | cons x xs ih =>
    unfold cover at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp only [neighbours,List.length_map,List.length_append,List.length_range]
    omega

theorem crop_size (n w : Nat) :
    count (cells n) (fun p => gap n p ≤ w ∧ ¬regular n p) ≤ 624*w+312 := by
  let P := fun p => gap n p ≤ w ∧ ¬regular n p
  let l := cover n w (badAxes n)
  have hit {x y : Nat} (hx : x < n) (hy : y < n) (d : gap n (x,y) ≤ w)
      (bad : ¬ (12 ≤ level n x ∧ 2*level n x + 54 ≤ n)) :
      (x,y) ∈ l :=
    List.mem_flatMap.mpr ⟨x,bad_mem hx bad,List.mem_map.mpr ⟨y,near_mem hy d,rfl⟩⟩
  have sub : select (cells n) P ⊆ l ++ l.map Prod.swap := by
    rintro ⟨x,y⟩ a
    obtain ⟨mem,d,bad⟩ := mem_select.mp a
    obtain ⟨hx,hy⟩ := cells_mem.mp mem
    apply List.mem_append.mpr
    by_cases e : 12 ≤ level n x ∧ 2*level n x + 54 ≤ n
    · have d' : gap n (y,x) ≤ w := by
        change gap n (x,y) ≤ w at d
        simpa only [gap,Nat.add_comm] using d
      exact .inr (List.mem_map.mpr ⟨(y,x),hit hy hx d' (fun h => bad ⟨e,h⟩),rfl⟩)
    exact .inl (hit hx hy d e)
  have z := (select_nodup (cells_nodup n) P).length_le_of_subset sub
  have len : l.length = (4*w+2)*78 := by
    rw [show l = cover n w (badAxes n) from rfl,cover_len]
    simp [badAxes]
  rw [List.length_append,List.length_map,len] at z
  change (select (cells n) P).length ≤ _
  omega

theorem crop_bound (n w : Nat) :
    count (cells n) (fun p => gap n p ≤ w ∧ ¬regular n p) ≤ 1000*(w+1) := by
  have := crop_size n w
  omega

end GuardStrips.SquareHall
