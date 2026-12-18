import GuardStrips.HallDefect

/-! A direct lower bound on the matching cardinality from indexed,
pairwise disjoint edges; neither shore needs to be enumerated by the
index list. -/

namespace GuardStrips.Hall

universe u v
variable {α : Type u} {β : Type v}

private theorem count_map_le {is : List Nat} {xs : List α} {P : Nat → Prop} {Q : α → Prop}
    (F : Nat → α) (nd : is.Nodup) (inj : ∀ i j, F i = F j → i = j)
    (valid : ∀ i ∈ is, P i → F i ∈ xs ∧ Q (F i)) : count is P ≤ count xs Q := by
  have unique : ((select is P).map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ (select_nodup nd P)
    exact fun {i j} ne e => ne (inj i j e)
  have sub : (select is P).map F ⊆ select xs Q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨mem,on⟩ := mem_select.mp hi
    exact mem_select.mpr (valid i mem on)
  simpa only [count,List.length_map] using unique.length_le_of_subset sub

/-- Every minimum vertex cover pays at least once per disjoint edge. -/
theorem disjoint_edges {xs : List α} {ys : List β} {R : α → β → Prop}
    (m : Nat) (F : Nat → α) (G : Nat → β)
    (left : ∀ i j, F i = F j → i = j)
    (right : ∀ i j, G i = G j → i = j)
    (edge : ∀ i, i < m → F i ∈ xs ∧ G i ∈ ys ∧ R (F i) (G i)) :
    m + defect xs ys R ≤ xs.length := by
  obtain ⟨P,Q,c,tight⟩ := least_cover xs ys R
  have l : count (List.range m) (fun i => P (F i)) ≤ count xs P :=
    count_map_le F List.nodup_range left (fun i h pi => ⟨(edge i (List.mem_range.mp h)).1,pi⟩)
  have r : count (List.range m) (fun i => ¬P (F i)) ≤ count ys Q := by
    apply count_map_le G List.nodup_range right
    intro i hi off
    obtain ⟨a,b,e⟩ := edge i (List.mem_range.mp hi)
    exact ⟨b,(c _ a _ b e).resolve_left off⟩
  have x := count_complement (List.range m) (fun i => P (F i))
  rw [List.length_range] at x
  omega

end GuardStrips.Hall
