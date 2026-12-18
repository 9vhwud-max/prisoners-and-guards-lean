import GuardStrips.LedgeProfile

namespace GuardStrips.Ledge
open Rings SquareHall SquareHall.Normal Hall
open Band (M)
set_option maxHeartbeats 400000
attribute [local irreducible] toll potential initial test sample refMask packed

variable {n : Nat} {f : Field}

theorem packed_crop (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) (v : Bool) (t : Nat) (ht : t<10*laps n+2) :
    crop v t (sample v (packed n f) t) = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  apply Classical.or_iff_not_imp_left.mpr
  intro off
  have r := loc_mem n v t i.val (by omega) i.isLt
  have x := cells_mem.mp r
  apply Nat.le_trans (sample_le _ _ _ _ i.isLt)
  rw [← ref_get n v t i.val (by omega) i.isLt]
  apply Nat.le_of_not_gt
  intro more
  have b : get (packed n f) (loc v t i.val) ≤ 1 := bit (packed_legal hn g) x.1 x.2
  have h : loc v t i.val ∈ plus (side n) (packed n f) :=
    extras_mem.mpr ⟨x.1,x.2,show get (packed n f) (loc v t i.val) = 1 from by omega,
      show get (reference (side n)) (loc v t i.val) = 0 from by omega⟩
  obtain ⟨p,hp,e⟩ := insert_source h
  have d := (pack_region (change_mem (show p ∈ changeSet n f (reference n) from
    List.mem_append.mpr (.inl hp)))).2.2.2.2
  rw [e] at d
  have u := a p hp
  unfold mid at u
  cases v <;> simp only [loc,ite_true,ite_false,Bool.false_eq_true] at d <;> omega

theorem cost_match (n : Nat) (v : Bool) :
    cost (sample v (reference (side n))) 0 (10*laps n) = laps n * quota v := by
  rw [←ref_cost]
  suffices h : ∀ m, m ≤ 10*laps n → cost (sample v (reference (side n))) 0 m =
      cost (refMask v) 0 m from h _ (by omega)
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro hm
    rw [cost,cost,ih (by omega),Nat.zero_add,ref_eq n v m (by omega)]

theorem cost_bound (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) (v : Bool) (cert : test v) :
    cost (sample v (packed n f)) 0 (10*laps n) ≤
    cost (sample v (reference (side n))) 0 (10*laps n) := by
  have h := telescope v cert (sample v (packed n f)) (laps n) (by
    intro t ht
    exact ⟨packed_crop hn g a v t ht,from_board (packed_legal hn g) _ _
      (by unfold laps at ht; unfold side; omega)⟩)
  rw [edge_eq n f v 0 (by omega) (by omega),edge_eq n f v 1 (by omega) (by omega),
    edge_eq n f v _ (.inr (Nat.le_refl _)) (by omega),
    edge_eq n f v (10*laps n+1) (by omega) (by omega),ref_period v _ 1,
    show refMask v (10*laps n) = refMask v 0 from ref_period v (laps n) 0] at h
  rw [cost_match n v]
  omega

end GuardStrips.Ledge
