import GuardStrips.CornerNormal

/-! # One-sided accounting for a transplanted edit

Each addition needs a vacant image. A deletion whose image is vacant
costs nothing, so the planted gain may be strictly larger. -/
namespace GuardStrips.SquareHall.TracePlant
open Rings Normal
variable {n N : Nat} {f g b : Field} {J : Point → Point}

private theorem gain_on (xs : List Point)
    (bits : ∀ y ∈ xs, b y.1 y.2 ≤ 1)
    (free : ∀ a ∈ extras n f g, b (J a).1 (J a).2 = 0) :
    (xs.map fun y => plant n f g b J y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (holes n f g).map J))).length ≥
    (xs.map fun y => b y.1 y.2).sum +
      (xs.filter (fun y => decide (y ∈ (extras n f g).map J))).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y xs ih =>
    have old := bits y (List.mem_cons_self)
    have step := ih (fun p m => bits p (List.mem_cons_of_mem _ m))
    have e : y ∈ (extras n f g).map J → b y.1 y.2 = 0 := by
      intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact free a ha
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    conv => lhs; lhs; lhs; unfold plant
    simp only [Prod.eta]
    split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem plant_gain (ok : legal n f) (refok : legal n g) (bk : legal N b)
    (inj : ∀ a c, J a = J c → a = c)
    (fits : ∀ a ∈ changeSet n f g, J a ∈ cells N)
    (free : ∀ a ∈ extras n f g, b (J a).1 (J a).2 = 0) :
    total N b + total n f ≤ total N (plant n f g b J) + total n g := by
  have a := balance ok refok
  have d := gain_on (cells N)
    (fun y m => bit bk (cells_mem.mp m).1 (cells_mem.mp m).2) free
  rw [← total_cells,← total_cells] at d
  have l : ((cells N).filter (fun y => decide (y ∈ (holes n f g).map J))).length ≤
      (holes n f g).length := by
    have h : (cells N).filter (fun y => decide (y ∈ (holes n f g).map J)) ⊆
        (holes n f g).map J :=
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    simpa only [List.length_map] using List.Nodup.length_le_of_subset ((cells_nodup N).filter _) h
  have r : (extras n f g).length ≤
      ((cells N).filter (fun y => decide (y ∈ (extras n f g).map J))).length := by
    have nd : ((extras n f g).map J).Nodup := List.pairwise_map.mpr
      ((extras_nodup _ _ _).imp fun ne e => ne (inj _ _ e))
    have sub : (extras n f g).map J ⊆
        (cells N).filter (fun y => decide (y ∈ (extras n f g).map J)) := by
      intro y m
      refine List.mem_filter.mpr ⟨?_,decide_eq_true m⟩
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact fits x (List.mem_append.mpr (.inl h))
    simpa only [List.length_map] using nd.length_le_of_subset sub
  omega

end GuardStrips.SquareHall.TracePlant
