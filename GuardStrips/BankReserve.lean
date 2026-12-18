import GuardStrips.BankTight

/-! Avoidance and release. The hole can be specified in advance; the
result does not remove all individually avoidable holes simultaneously. -/
namespace GuardStrips.SquareHall.Bank
open Rings Wing Hall
variable {n : Nat} {f : Field} {q : Point} {A : Point → Prop}

theorem twin_mono {B : Point → Prop} (d : Twin n f A q)
    (m : ∀ p ∈ requests n f, A p → B p) : Twin n f B q := by
  obtain ⟨k,z,j,⟨u,a,b,c⟩,v,r,s,t⟩ := d
  exact ⟨k,z,j,⟨u,a,m _ a b,c⟩,v,r,m _ r s,t⟩

private theorem drop_one {xs : List Point} (nd : xs.Nodup) (a : Point → Prop) (q : Point) :
    count xs a ≤ count xs (fun t => a t ∧ t≠q) + 1 := by
  have u := count_split xs (fun t => t=q) a
  rw [count_select,count_select] at u
  have lo : count xs (fun t => t=q ∧ a t) ≤ 1 :=
    (select_nodup nd _).length_le_of_subset (show select xs _ ⊆ [q] from
      fun _ h => List.mem_singleton.mpr (mem_select.mp h).2.1)
  have hi : count xs (fun t => ¬t=q ∧ a t) ≤ count xs (fun t => a t ∧ t≠q) :=
    count_mono (fun _ _ e => And.intro e.2 e.1)
  omega

theorem reserve_cut (hn : 20≤n) (ok : legal n f) (r : rightSet n f A)
    (avoid : ¬Twin n f A q) :
    count (requests n f) A ≤
      count (minus n f) (fun t => near (requests n f) close A t ∧ t≠q) := by
  by_cases e : count (minus n f) (near (requests n f) close A) ≤ count (requests n f) A
  · have a := movable_cut hn ok (fun p => regular n p ∧ A p)
      (fun p m t => outer_movable t.1 (.inr (r p (mem_select.mpr ⟨m,t.1⟩) t.2)))
    unfold requests
    rw [count_select]
    refine Nat.le_trans a (count_mono ?_)
    rintro t m ⟨p,v,⟨b,c⟩,d⟩
    have l : near (requests n f) close A t := ⟨p,mem_select.mpr ⟨v,b⟩,c,d⟩
    exact ⟨l,fun h => avoid (h ▸ tight hn ok r e m l)⟩
  · have := drop_one (holes_nodup n f (reference n)) (near (requests n f) close A) q
    unfold minus at *
    omega

theorem reserve (hn : 20≤n) (ok : legal n f) (r : rightSet n f A)
    (avoid : ¬Twin n f A q) :
    ∃ J : Point → Point,
      (∀ p ∈ requests n f, A p → J p ∈ minus n f ∧ close p (J p) ∧ J p≠q) ∧
      (∀ p ∈ requests n f, A p → ∀ t ∈ requests n f, A t → J p=J t → p=t) := by
  have cut : Condition (select (requests n f) A) (minus n f)
      (fun p t => close p t ∧ t≠q) 0 := by
    intro B
    rw [count_select,Nat.add_zero]
    have r' : rightSet n f (fun p => A p ∧ B p) := fun p m d => r p m d.1
    refine Nat.le_trans (reserve_cut hn ok r' (q:=q)
      (fun d => avoid (twin_mono d (fun _ _ e => e.1)))) (count_mono ?_)
    rintro t m ⟨⟨p,v,⟨b,c⟩,d⟩,z⟩
    exact ⟨p,mem_select.mpr ⟨v,b⟩,c,d,z⟩
  obtain ⟨J,a,b⟩ := perfect (select_nodup (select_nodup (extras_nodup _ _ _) _) _)
    (holes_nodup _ _ _) cut
  exact ⟨J,fun p m d => a p (mem_select.mpr ⟨m,d⟩),
    fun p m d t u v => b p (mem_select.mpr ⟨m,d⟩) t (mem_select.mpr ⟨u,v⟩)⟩

end GuardStrips.SquareHall.Bank
