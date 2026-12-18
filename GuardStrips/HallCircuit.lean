import GuardStrips.HallFinite

/-! # Minimal witnesses to failure of Hall's condition

A circuit has defect exactly one. Deleting any left vertex preserves its
whole neighbourhood and restores Hall's inequalities. In particular,
right vertices have at least two neighbours and every nontrivial cut on
the left has a common neighbour. The one-vertex, empty-neighbourhood
case is allowed. Predicates are compared only on the listed vertices. -/
namespace GuardStrips.Hall

universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {Q : α → Prop}

structure Circuit (xs : List α) (ys : List β) (R : α → β → Prop) (Q : α → Prop) : Prop where
  nodup : xs.Nodup
  balance : count xs Q = count ys (near xs R Q) + 1
  below : ∀ p : α → Prop, (∀ x ∈ xs, p x → Q x) → (∃ x ∈ xs, Q x ∧ ¬ p x) →
    count xs p ≤ count ys (near xs R p)

private theorem strict_count {p q : α → Prop} (sub : ∀ x ∈ xs, p x → q x)
    (miss : ∃ x ∈ xs, q x ∧ ¬p x) : count xs p < count xs q := by
  have s := count_split xs p q
  rw [count_select,count_select] at s
  obtain ⟨x,hx,hq,hp⟩ := miss
  have pos : 0 < count xs (fun x => ¬p x ∧ q x) := count_pos.mpr ⟨x,hx,hp,hq⟩
  have e : count xs (fun x => p x ∧ q x) = count xs p :=
    count_congr (fun x hx => ⟨And.left,fun h => ⟨h,sub x hx h⟩⟩)
  omega

private theorem drop_le (hx : xs.Nodup) (Q : α → Prop) (x : α) :
    count xs Q ≤ count xs (fun z => Q z ∧ z≠x) + 1 := by
  have one : select xs (fun z => z=x) ⊆ [x] :=
    fun z h => List.mem_singleton.mpr (mem_select.mp h).2
  have l : (select xs (fun z => z=x)).length ≤ 1 :=
    (select_nodup hx _).length_le_of_subset one
  have a := Nat.le_trans (count_le _ Q) l
  have s := count_split xs (fun z => z=x) Q
  have eq : count (select xs (fun z => ¬ z=x)) Q = count xs (fun z => Q z ∧ z≠x) := by
    rw [count_select]
    exact count_congr (fun _ _ => and_comm)
  omega

/-- Extract a circuit inside *any specified* deficient set. -/
theorem circuit_inside (hx : xs.Nodup) (bad : count ys (near xs R Q) < count xs Q) :
    ∃ p, (∀ x ∈ xs, p x → Q x) ∧ Circuit xs ys R p := by
  generalize hk : count xs Q = k
  induction k using Nat.strongRecOn generalizing Q with
  | ind k ih =>
    by_cases smaller : ∃ p : α → Prop, (∀ x ∈ xs, p x → Q x) ∧
        (∃ x ∈ xs, Q x ∧ ¬p x) ∧ count ys (near xs R p) < count xs p
    · obtain ⟨p,sub,miss,deficit⟩ := smaller
      obtain ⟨q,below,c⟩ := ih _ (show count xs p < k by rw [← hk]; exact strict_count sub miss)
        deficit rfl
      exact ⟨q,fun x hq t => sub x hq (below x hq t),c⟩
    have good (p : α → Prop) (sub : ∀ x ∈ xs, p x → Q x) (miss : ∃ x ∈ xs, Q x ∧ ¬p x) :
        count xs p ≤ count ys (near xs R p) :=
      Nat.le_of_not_gt (fun d => smaller ⟨p,sub,miss,d⟩)
    refine ⟨Q,fun _ _ h => h,hx,?_,good⟩
    obtain ⟨x,mem,yes⟩ := count_pos.mp (show 0 < count xs Q by omega)
    let p := fun z => Q z ∧ z≠x
    have e := good p (fun _ _ h => h.1) ⟨x,mem,yes,fun h => h.2 rfl⟩
    have le : count ys (near xs R p) ≤ count ys (near xs R Q) := by
      apply count_mono
      rintro y _ ⟨z,hz,sel,r⟩
      exact ⟨z,hz,sel.1,r⟩
    have u : count xs Q ≤ count xs p + 1 := drop_le hx _ x
    omega

theorem circuit (hx : xs.Nodup) (bad : ¬Condition xs ys R 0) :
    ∃ Q, Circuit xs ys R Q := by
  obtain ⟨Q,h⟩ := Classical.not_forall.mp bad
  obtain ⟨p,_,c⟩ := circuit_inside hx (Q:=Q) (ys:=ys) (R:=R) (by omega)
  exact ⟨p,c⟩

namespace Circuit
variable (c : Circuit xs ys R Q)
include c

theorem pos : 0 < count xs Q := by rw [c.balance]; omega

theorem witness : ¬Condition xs ys R 0 := by
  intro h
  have := h Q
  have := c.balance
  omega

theorem proper (p : α → Prop) (sub : ∀ x ∈ xs, p x → Q x) (miss : ∃ x ∈ xs, Q x ∧ ¬p x) :
    Condition (select xs p) ys R 0 := by
  intro q
  rw [count_select,Nat.add_zero]
  obtain ⟨x,hx,hq,hp⟩ := miss
  refine Nat.le_trans (c.below _ (fun z hz h => sub z hz h.1)
    ⟨x,hx,hq,fun h => hp h.1⟩) ?_
  apply count_mono
  rintro y _ ⟨z,hz,⟨a,b⟩,r⟩
  exact ⟨z,mem_select.mpr ⟨hz,a⟩,b,r⟩

theorem survives (x : α) (y : β) (hy : y ∈ ys) (touch : near xs R Q y) :
    near xs R (fun z => Q z ∧ z≠x) y := by
  obtain ⟨z,hz,qz,r⟩ := touch
  by_cases e : z=x
  · subst z
    apply Classical.byContradiction
    intro absent
    let p := fun z => Q z ∧ z≠x
    have s : count ys (near xs R p) < count ys (near xs R Q) := by
      refine strict_count ?_ ⟨y,hy,⟨x,hz,qz,r⟩,absent⟩
      rintro w _ ⟨u,hu,sel,adj⟩
      exact ⟨u,hu,sel.1,adj⟩
    have := c.below p (fun _ _ h => h.1) ⟨x,hz,qz,fun h => h.2 rfl⟩
    have b : count xs Q ≤ count xs p+1 := drop_le c.nodup _ x
    have := c.balance
    omega
  exact ⟨z,hz,⟨qz,e⟩,r⟩

theorem double (y : β) (hy : y ∈ ys) (touch : near xs R Q y) :
    ∃ x ∈ xs, ∃ z ∈ xs, Q x ∧ Q z ∧ x≠z ∧ R x y ∧ R z y := by
  obtain ⟨x,mx,qx,rx⟩ := touch
  obtain ⟨z,mz,⟨qz,ne⟩,rz⟩ := c.survives x y hy ⟨x,mx,qx,rx⟩
  exact ⟨x,mx,z,mz,qx,qz,Ne.symm ne,rx,rz⟩

theorem connected (p : α → Prop)
    (left : 0 < count xs (fun x => Q x ∧ p x))
    (right : 0 < count xs (fun x => Q x ∧ ¬p x)) :
    ∃ y ∈ ys, near xs R (fun x => Q x ∧ p x) y ∧ near xs R (fun x => Q x ∧ ¬p x) y := by
  let a := fun x => Q x ∧ p x
  let b := fun x => Q x ∧ ¬p x
  have cut : count xs a + count xs b = count xs Q := by
    have h := count_split xs p Q
    rw [count_select,count_select] at h
    simpa only [a,b,and_comm] using h
  obtain ⟨x,mx,hx,px⟩ := count_pos.mp left
  obtain ⟨z,mz,hz,pz⟩ := count_pos.mp right
  have l := c.below a (fun _ _ h => h.1) ⟨z,mz,hz,fun h => pz h.2⟩
  have r := c.below b (fun _ _ h => h.1) ⟨x,mx,hx,fun h => h.2 px⟩
  apply Classical.byContradiction
  intro no
  have u : count ys (near xs R a) + count ys (near xs R b) ≤ count ys (near xs R Q) := by
    rw [← count_split ys (near xs R a) (near xs R Q),count_select,count_select]
    apply Nat.add_le_add
    · apply count_mono
      rintro y _ ⟨w,hw,sel,t⟩
      exact ⟨⟨w,hw,sel,t⟩,w,hw,sel.1,t⟩
    · apply count_mono
      rintro y hy ⟨w,hw,sel,t⟩
      exact ⟨fun v => no ⟨y,hy,v,w,hw,sel,t⟩,w,hw,sel.1,t⟩
  have := c.balance
  omega

end Circuit
end GuardStrips.Hall
