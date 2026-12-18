import GuardStrips.HearthProfile

namespace GuardStrips.Hearth
open Rings SquareHall SquareHall.Normal Hall
open Ledge (insert_source)
open SquareHall.Wing (delta_eq)
set_option maxHeartbeats 1100000
attribute [local irreducible] toll potential initial test sample refMask packed

variable {n : Nat} {f : Field}

theorem packed_crop (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) (t : Nat) (ht : t<10*laps n+2) :
    crop t (sample (packed n f) t) = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  apply Classical.or_iff_not_imp_left.mpr
  intro off
  have r := loc_mem n t i.val (by omega) i.isLt
  have x := cells_mem.mp r
  apply Nat.le_trans (sample_le _ _ _ i.isLt)
  rw [← ref_get n t i.val (by omega) i.isLt]
  apply Nat.le_of_not_gt
  intro more
  have b : get (packed n f) (loc t i.val) ≤ 1 := bit (packed_legal hn g) x.1 x.2
  have h : loc t i.val ∈ plus (side n) (packed n f) :=
    extras_mem.mpr ⟨x.1,x.2,show get (packed n f) (loc t i.val) = 1 from by omega,
      show get (reference (side n)) (loc t i.val) = 0 from by omega⟩
  obtain ⟨p,hp,e⟩ := insert_source h
  have d := delta_eq (change_mem (show p ∈ changeSet n f (reference n) from
    List.mem_append.mpr (.inl hp)))
  rw [e] at d
  have u := a p hp
  unfold mid at u
  simp only [loc] at d <;> omega

theorem cost_match (n : Nat) :
    cost (sample (reference (side n))) 0 (10*laps n) = laps n * quota := by
  rw [←ref_cost]
  suffices h : ∀ m, m ≤ 10*laps n → cost (sample (reference (side n))) 0 m =
      cost refMask 0 m from h _ (by omega)
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro hm
    rw [cost,cost,ih (by omega),Nat.zero_add,ref_eq n m (by omega)]

theorem cost_bound (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) (cert : test) :
    cost (sample (packed n f)) 0 (10*laps n) ≤
    cost (sample (reference (side n))) 0 (10*laps n) := by
  have h := telescope cert (sample (packed n f)) (laps n) (by
    intro t ht
    exact ⟨packed_crop hn g a t ht,from_board (packed_legal hn g) _
      (by unfold laps at ht; unfold side; omega)⟩)
  rw [edge_eq n f g 0 (by omega) (by omega),edge_eq n f g 1 (by omega) (by omega),
    edge_eq n f g _ (.inr (Nat.le_refl _)) (by omega),
    edge_eq n f g (10*laps n+1) (by omega) (by omega),ref_period _ 1,
    show refMask (10*laps n) = refMask 0 from ref_period (laps n) 0] at h
  rw [cost_match n]
  omega

end GuardStrips.Hearth
