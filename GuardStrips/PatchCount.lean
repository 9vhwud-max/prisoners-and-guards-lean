import GuardStrips.PatchModel

/-!
# Exact gain of a transplanted patch

Only the images of changed sites need to be in bounds and agree with
the old patch. The score calculation is independent of the geometry and
of the legality of the planted field.
-/

namespace GuardStrips.SquareHall
open Rings
variable {n N : Nat} {f g b : Field} {J : Point → Point} {p q : Point}

theorem changeSet_mem (ok : legal n f) (refok : legal n g) :
    p ∈ changeSet n f g ↔ p ∈ cells n ∧ f p.1 p.2 ≠ g p.1 p.2 := by
  simp only [changeSet,List.mem_append,extras_mem,cells_mem]
  constructor
  · intro h; omega
  · rintro ⟨⟨hx,hy⟩,e⟩
    have := bit ok hx hy
    have := bit refok hx hy
    omega

private theorem image_mem (inj : ∀ a c, J a = J c → a = c) (xs : List Point) :
    J p ∈ xs.map J ↔ p ∈ xs := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    rwa [← inj a p eq]
  · exact fun h => List.mem_map.mpr ⟨p,h,rfl⟩

theorem plant_image (ok : legal n f) (refok : legal n g)
    (inj : ∀ a c, J a = J c → a = c) (mem : p ∈ cells n)
    (same : b (J p).1 (J p).2 = g p.1 p.2) :
    plant n f g b J (J p).1 (J p).2 = f p.1 p.2 := by
  obtain ⟨hx,hy⟩ := cells_mem.mp mem
  have := bit ok hx hy
  have := bit refok hx hy
  simp only [plant,Prod.eta,image_mem inj,extras_mem,same]
  split <;> first | omega | split <;> omega

theorem plant_outside (absent : ∀ a ∈ changeSet n f g, J a ≠ q) :
    plant n f g b J q.1 q.2 = b q.1 q.2 := by
  simp only [plant,Prod.eta]
  split
  · rename_i h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    exact False.elim (absent a (List.mem_append.mpr (.inl ha)) eq)
  split
  · rename_i h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    exact False.elim (absent a (List.mem_append.mpr (.inr ha)) eq)
  · rfl

private theorem image_card {xs : List Point} (nd : xs.Nodup)
    (inj : ∀ a c, J a = J c → a = c) (fits : ∀ a ∈ xs, J a ∈ cells N) :
    ((cells N).filter (fun y => decide (y ∈ xs.map J))).length = xs.length := by
  have unique : (xs.map J).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ nd
    exact fun {a c} ne eq => ne (inj a c eq)
  have perm : ((cells N).filter (fun y => decide (y ∈ xs.map J))).Perm (xs.map J) := by
    apply (List.perm_ext_iff_of_nodup ((cells_nodup N).filter _) unique).mpr
    intro y
    rw [List.mem_filter,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact fits a ha
  simpa only [List.length_map] using perm.length_eq

private theorem patch_balance (xs : List Point)
    (fits : ∀ a ∈ changeSet n f g, b (J a).1 (J a).2 = g a.1 a.2) :
    (xs.map fun y => plant n f g b J y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (holes n f g).map J))).length =
    (xs.map fun y => b y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (extras n f g).map J))).length := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    have e : y ∈ (extras n f g).map J → b y.1 y.2 = 0 := by
      intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (fits a (List.mem_append.mpr (.inl ha))).trans (extras_mem.mp ha).2.2.2
    have d : y ∈ (holes n f g).map J → b y.1 y.2 = 1 := by
      intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (fits a (List.mem_append.mpr (.inr ha))).trans (holes_mem.mp ha).2.2.1
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    conv => lhs; lhs; lhs; unfold plant
    simp only [Prod.eta]
    split <;> split <;> (try simp only [List.length_cons]) <;> grind

/-- The baseline board need not be legal for this arithmetic identity. -/
theorem plant_count (ok : legal n f) (refok : legal n g) (_bok : legal N b)
    (inj : ∀ a c, J a = J c → a = c)
    (fits : ∀ a ∈ changeSet n f g, J a ∈ cells N ∧ b (J a).1 (J a).2 = g a.1 a.2) :
    total N (plant n f g b J) + total n g = total N b + total n f := by
  have a := balance ok refok
  have d := patch_balance (n:=n) (f:=f) (g:=g) (b:=b) (J:=J) (cells N)
    (fun p h => (fits p h).2)
  rw [image_card (holes_nodup n f g) inj (fun p h => (fits p (List.mem_append.mpr (.inr h))).1),
      image_card (extras_nodup n f g) inj (fun p h => (fits p (List.mem_append.mpr (.inl h))).1),
      ← total_cells,← total_cells] at d
  omega

end GuardStrips.SquareHall
