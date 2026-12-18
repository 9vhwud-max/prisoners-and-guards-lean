import GuardStrips.LayerChain

/-! # Five disjoint charges after allowing arbitrary deletion phases

For the first three requests the insertion itself forces 2, 3, 2
deletions respectively in its eight neighbours. The fourth request
must relieve two other centres. Their closed neighbourhoods overlap
at the request itself, which cannot be deleted. All five bills are
therefore on pairwise disjoint sets of phases. -/
namespace GuardStrips.SquareHall.Layer.Chain
open Rings Hall
set_option maxHeartbeats 1300000

private abbrev Key := Int × Nat

private def nine (z : Point) : List Key :=
  let atPos := fun i j => Fold.phase (z.1+i-1,z.2+j-1)
  [atPos 1 1, atPos 0 0, atPos 1 0, atPos 2 0, atPos 0 1,
    atPos 2 1, atPos 0 2, atPos 1 2, atPos 2 2]

/-- A closed window, excluding the phase of a protected addition. -/
def till (p z : Point) : List (Int × Nat) :=
  (nine z).filter fun x => decide (x ≠ Fold.phase p)

private def stencil (f : Field) (z : Point) : Field :=
  fun i j => f (z.1+i-1) (z.2+j-1)

private def fee (b : Sheet) (p : Point) : Field := fun x y =>
  if Fold.phase (x,y) ≠ Fold.phase p ∧ Fold.phase (x,y) ∈ b.del.map Fold.phase then 1 else 0

variable {p z : Point} {b : Sheet} {r : Nat}

private theorem till_eq (xs : List Key) (b : Sheet) (p : Point) :
    count (xs.filter fun x => decide (x ≠ Fold.phase p)) (fun t => t ∈ b.del.map Fold.phase) =
    count xs (fun t => t ≠ Fold.phase p ∧ t ∈ b.del.map Fold.phase) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases e : x ≠ Fold.phase p
    · rw [ite_eq_left (decide_eq_true e),count_cons,count_cons,ih]
      simp only [ne_eq,e,not_false_eq_true,true_and]
    simp only [e,decide_false,Bool.false_eq_true,ite_false,count_cons,false_and,Nat.zero_add,ih]

private theorem charge (b : Sheet) (p z : Point) :
    count (till p z) (fun t => t ∈ b.del.map Fold.phase) =
      fee b p z.1 z.2 + around (stencil (fee b p) z) := by
  unfold till
  rw [till_eq]
  simp only [nine,count_cons,count_nil,fee,stencil,around,Nat.add_sub_cancel,Nat.add_zero,
    Nat.add_assoc]

private theorem single_le (m : p ∈ b.add) (x y : Nat) :
    image ⟨[p],[]⟩ x y ≤ image b x y + fee b p x y := by
  have e : Fold.phase p ∈ b.add.map Fold.phase := List.mem_map_of_mem m
  have bit := (Fold.Strip.template_law 0).bin x y
  by_cases v : Fold.phase (x,y) = Fold.phase p
  · simp [image,v,e]
  simp only [image,List.map_nil,List.map_cons,List.mem_singleton,List.not_mem_nil,v,ite_false]
  by_cases d : Fold.phase (x,y) ∈ b.del.map Fold.phase
  · simp only [fee,v,d,ne_eq,not_false_eq_true,true_and,ite_true]
    omega
  rw [ite_eq_right d]
  split <;> omega

private theorem rim (m : p ∈ b.add) :
    around (stencil (image ⟨[p],[]⟩) z) ≤
      around (stencil (image b) z) + around (stencil (fee b p) z) := by
  have h : around (stencil (image ⟨[p],[]⟩) z) ≤
      around (stencil (fun x y => image b x y + fee b p x y) z) := by
    unfold around stencil
    repeat' first | apply Nat.add_le_add | exact single_le m _ _
  simp only [around,stencil] at *
  omega

/-- If adding p alone overloads an occupied centre z, one deletion
is compulsory. At the added centre the entire excess must be paid. -/
theorem local_bill (ok : Sound b) (s : Fold.sees z p)
    (kind : r = 1 ∨ p = z)
    (base : image ⟨[p],[]⟩ z.1 z.2 = 1)
    (load : 4 + r ≤ around (fun i j => image ⟨[p],[]⟩ (z.1+i-1) (z.2+j-1))) :
    r * (if p ∈ b.add then 1 else 0) ≤
      count (till p z) (fun t => t ∈ b.del.map Fold.phase) := by
  by_cases m : p ∈ b.add
  · rw [ite_eq_left m,Nat.mul_one,charge]
    have testZ := ok.2 p m z s
    change test 8 (stencil (image b) z) at testZ
    change 4 + r ≤ around (stencil (image ⟨[p],[]⟩) z) at load
    have h := rim (z:=z) m
    rcases testZ with gone | kept
    · change image b (z.1+1-1) (z.2+1-1) = 0 at gone
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at gone
      have pay := single_le m z.1 z.2
      rcases kind with one|eq
      · omega
      subst p
      have e : Fold.phase (z.1,z.2) ∈ b.add.map Fold.phase := List.mem_map_of_mem m
      simp only [image,e,ite_true] at gone
      contradiction
    omega
  rw [ite_eq_right m,Nat.mul_zero]
  exact Nat.zero_le _

private theorem all_five :
    (till (18,16) (18,16) ++ till (21,18) (21,18) ++ till (23,21) (23,21) ++
      till (26,24) (25,25) ++ till (26,24) (27,23)).Nodup := by decide

private theorem cat (xs ys : List Key) (P : Key → Prop) :
    count (xs ++ ys) P = count xs P + count ys P := by
  simp only [count,select,List.filter_append,List.length_append]

/-- No restriction on the locations, phases, or repetitions of deletions. -/
theorem free_price (b : Sheet) (m : b.add ⊆ A) (ok : Sound b) :
    b.add.length + b.add.length + count b.add (fun p => p = (21,18)) ≤ b.del.length := by
  have a := local_bill (p:=(18,16)) (z:=(18,16)) (r:=2) ok
    (by unfold Fold.sees; decide) (.inr rfl) (by decide) (by decide)
  have e := local_bill (p:=(21,18)) (z:=(21,18)) (r:=3) ok
    (by unfold Fold.sees; decide) (.inr rfl) (by decide) (by decide)
  have c := local_bill (p:=(23,21)) (z:=(23,21)) (r:=2) ok
    (by unfold Fold.sees; decide) (.inr rfl) (by decide) (by decide)
  have d := local_bill (p:=(26,24)) (z:=(25,25)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have f := local_bill (p:=(26,24)) (z:=(27,23)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have all := (select_nodup all_five (fun t => t ∈ b.del.map Fold.phase)).length_le_of_subset
    (l₂:=b.del.map Fold.phase) (fun _ h => (mem_select.mp h).2)
  rw [← count,List.length_map] at all
  simp only [cat] at all
  have nd : b.add.Nodup := List.Pairwise.of_map (S:=fun x y => x ≠ y) Fold.phase
    (fun _ _ ne eq => ne (congrArg Fold.phase eq)) ok.1
  have len : b.add.length ≤ count A (fun p => p ∈ b.add) :=
    nd.length_le_of_subset (fun _ h => mem_select.mpr ⟨m h,h⟩)
  have extra : count b.add (fun p => p = (21,18)) ≤
      count [(21,18)] (fun p => p ∈ b.add) := by
    apply (select_nodup nd _).length_le_of_subset
    intro p h
    exact mem_select.mpr ⟨List.mem_singleton.mpr (mem_select.mp h).2,(mem_select.mp h).1⟩
  simp only [A,count_cons,count_nil] at len extra
  omega

end GuardStrips.SquareHall.Layer.Chain
