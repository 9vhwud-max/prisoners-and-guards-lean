import GuardStrips.TraceMap
import GuardStrips.TraceGain

/-! # Selective transplant accounting

Retain only nominated additions, but apply every deletion. A deletion
already vacant on the background can be credited back in full. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant

noncomputable def overlay (n : Nat) (f g b : Field) (J : Point → Point) (s : Point → Prop) : Field :=
  fun x y => if (x,y) ∈ (select (extras n f g) s).map J then 1
    else if (x,y) ∈ (holes n f g).map J then 0 else b x y

theorem overlay_bit {n : Nat} {f g b : Field} {J : Point → Point} {s : Point → Prop}
    {x y : Nat} (u : b x y ≤ 1) : overlay n f g b J s x y ≤ 1 := by
  unfold overlay
  split <;> (try split) <;> omega

private theorem on_cells {n : Nat} {f g b : Field} {J : Point → Point} {s r : Point → Prop}
    (xs : List Point) (bits : ∀ y ∈ xs, b y.1 y.2 ≤ 1)
    (free : ∀ a ∈ extras n f g, s a → b (J a).1 (J a).2 = 0)
    (paid : ∀ a ∈ holes n f g, r a → b (J a).1 (J a).2 = 0) :
    (xs.map fun y => overlay n f g b J s y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (select (holes n f g) (fun a => ¬r a)).map J))).length ≥
    (xs.map fun y => b y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (select (extras n f g) s).map J))).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y xs ih =>
    have old := bits y List.mem_cons_self
    have step := ih (fun p m => bits p (List.mem_cons_of_mem _ m))
    have ins : y ∈ (select (extras n f g) s).map J → b y.1 y.2 = 0 := by
      intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact free a (mem_select.mp ha).1 (mem_select.mp ha).2
    have del : y ∈ (holes n f g).map J →
        y ∈ (select (holes n f g) (fun a => ¬r a)).map J ∨ b y.1 y.2 = 0 := by
      intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      by_cases k : r a
      · exact .inr (paid a ha k)
      exact .inl (List.mem_map.mpr ⟨a,mem_select.mpr ⟨ha,k⟩,rfl⟩)
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    conv => lhs; lhs; lhs; unfold overlay
    simp only [Prod.eta]
    split <;> split <;> (try split) <;> (try simp only [List.length_cons]) <;> grind

/-- The estimate uses binary occupancy, not legality, on the target.
This permits several folds before the geometry is checked. -/
theorem gain {n N : Nat} {f g b : Field} {J : Point → Point} {s r : Point → Prop}
    (bk : ∀ x y, x<N → y<N → b x y ≤ 1) (inj : ∀ a c, J a = J c → a = c)
    (fits : ∀ a ∈ changeSet n f g, J a ∈ cells N)
    (free : ∀ a ∈ extras n f g, s a → b (J a).1 (J a).2 = 0)
    (paid : ∀ a ∈ holes n f g, r a → b (J a).1 (J a).2 = 0) :
    total N b + count (extras n f g) s + count (holes n f g) r ≤
      total N (overlay n f g b J s) + (holes n f g).length := by
  have d := on_cells (cells N)
    (fun y m => bk _ _ (cells_mem.mp m).1 (cells_mem.mp m).2) free paid
  rw [← total_cells,← total_cells] at d
  let H := select (holes n f g) (fun a => ¬r a)
  let A := select (extras n f g) s
  have l : ((cells N).filter (fun y => decide (y ∈ H.map J))).length ≤ H.length := by
    have sub : (cells N).filter (fun y => decide (y ∈ H.map J)) ⊆ H.map J :=
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    simpa only [List.length_map] using List.Nodup.length_le_of_subset ((cells_nodup N).filter _) sub
  have u : A.length ≤ ((cells N).filter (fun y => decide (y ∈ A.map J))).length := by
    have nd : (A.map J).Nodup := List.pairwise_map.mpr
      ((select_nodup (extras_nodup _ _ _) s).imp fun ne e => ne (inj _ _ e))
    have sub : A.map J ⊆ (cells N).filter (fun y => decide (y ∈ A.map J)) := by
      intro y m
      refine List.mem_filter.mpr ⟨?_,decide_eq_true m⟩
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
      exact fits a (List.mem_append.mpr (.inl (mem_select.mp h).1))
    simpa only [List.length_map] using nd.length_le_of_subset sub
  have c : count (holes n f g) r + H.length = (holes n f g).length :=
    count_complement (holes n f g) r
  change total N (overlay n f g b J s) +
      ((cells N).filter (fun y => decide (y ∈ H.map J))).length ≥
    total N b + ((cells N).filter (fun y => decide (y ∈ A.map J))).length at d
  change total N b + A.length + count (holes n f g) r ≤ _
  omega

end GuardStrips.SquareHall.Fold
