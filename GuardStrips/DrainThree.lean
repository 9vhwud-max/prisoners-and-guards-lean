import GuardStrips.Drain

/-! # Exact three-sector separator formula

No choice of compatible individual matchings is assumed. Block the same
set of right vertices in all three sectors. Total demand, less the size
of the blocked set, has maximum equal to the original Hall defect. -/
namespace GuardStrips.Hall.Drain
variable {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop}
  {A B C : α → Prop} {S T : β → Prop} {y : β} {d : Nat}

def Partition (A B C : α → Prop) :=
  ∀ x, (A x ∧ ¬B x ∧ ¬C x) ∨ (¬A x ∧ B x ∧ ¬C x) ∨ (¬A x ∧ ¬B x ∧ C x)

noncomputable def demand (xs : List α) (ys : List β) (R : α → β → Prop)
    (A B C : α → Prop) (S : β → Prop) :=
  loss (select xs A) ys R S + loss (select xs B) ys R S + loss (select xs C) ys R S

private theorem total (xs : List α) (h : Partition A B C) (u v w : α → Prop) :
    count (select xs A) u + count (select xs B) v + count (select xs C) w =
      count xs (fun x => (A x ∧ u x) ∨ (B x ∧ v x) ∨ (C x ∧ w x)) := by
  classical
  rw [count_select,count_select,count_select]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons,count_cons]
    rcases h x with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c] <;> omega

def two (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

def touches (xs : List α) (R : α → β → Prop) (A B C p : α → Prop) (z : β) :=
  two (near (select xs A) R p z) (near (select xs B) R p z) (near (select xs C) R p z)

private theorem union_bound (l : List β) (P S a b c : β → Prop)
    (h : ∀ z, P z → S z ∨ a z ∨ b z ∨ c z) :
    count l P + count l (fun z => two (a z) (b z) (c z)) ≤
      count l S + count l a + count l b + count l c := by
  classical
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [count_cons,count_cons,count_cons,count_cons,count_cons,count_cons]
    have := h z
    simp only [two] at *
    by_cases ha : a z <;> by_cases hb : b z <;> by_cases hc : c z <;>
      simp only [ha,hb,hc,ite_true,ite_false,true_and,false_and,or_true,or_false] at *
    all_goals split <;> split <;> grind

theorem witness (h : Partition A B C) (xs : List α) (ys : List β) (R : α → β → Prop)
    (S : β → Prop) :
    ∃ p, count ys (near xs R p) + demand xs ys R A B C S +
      count ys (fun z => ¬S z ∧ touches xs R A B C p z) ≤ count xs p + count ys S := by
  obtain ⟨u,r⟩ := worst (select xs A) ys R S
  obtain ⟨v,s⟩ := worst (select xs B) ys R S
  obtain ⟨w,t⟩ := worst (select xs C) ys R S
  let P := fun x => (A x ∧ u x) ∨ (B x ∧ v x) ∨ (C x ∧ w x)
  have e : count (select xs A) u + count (select xs B) v + count (select xs C) w =
      count xs P := total xs h u v w
  let a := fun z => ¬S z ∧ near (select xs A) R u z
  let b := fun z => ¬S z ∧ near (select xs B) R v z
  let c := fun z => ¬S z ∧ near (select xs C) R w z
  refine ⟨P,?_⟩
  have g : count ys (near xs R P) + count ys (fun z => two (a z) (b z) (c z)) ≤
      count ys S + count ys a + count ys b + count ys c := by
    apply union_bound
    rintro z ⟨x,m,k,i⟩
    by_cases y : S z
    · exact .inl y
    right
    rcases k with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
    · exact .inl ⟨y,x,mem_select.mpr ⟨m,p⟩,q,i⟩
    · exact .inr (.inl ⟨y,x,mem_select.mpr ⟨m,p⟩,q,i⟩)
    · exact .inr (.inr ⟨y,x,mem_select.mpr ⟨m,p⟩,q,i⟩)
  have mono (D : α → Prop) (l : α → Prop) (r : ∀ x, D x → P x → l x)
      (z : β) (m : near (select xs D) R P z) : near (select xs D) R l z := by
    obtain ⟨x,u,v,b⟩ := m
    exact ⟨x,u,r x (mem_select.mp u).2 v,b⟩
  have c1 := mono A u (by intro x; have := h x; unfold P; grind)
  have c2 := mono B v (by intro x; have := h x; unfold P; grind)
  have c3 := mono C w (by intro x; have := h x; unfold P; grind)
  have m : count ys (fun z => ¬S z ∧ touches xs R A B C P z) ≤
      count ys (fun z => two (a z) (b z) (c z)) := by
    apply count_mono
    rintro z _ ⟨l,⟨x,y⟩|⟨x,y⟩|⟨x,y⟩⟩
    · exact .inl ⟨⟨l,c1 _ x⟩,l,c2 _ y⟩
    · exact .inr (.inl ⟨⟨l,c1 _ x⟩,l,c3 _ y⟩)
    · exact .inr (.inr ⟨⟨l,c2 _ x⟩,l,c3 _ y⟩)
  unfold demand
  unfold a b c at g m
  omega

theorem demand_le (h : Partition A B C) (ok : Condition xs ys R d) (S : β → Prop) :
    demand xs ys R A B C S ≤ count ys S + d := by
  obtain ⟨p,a⟩ := witness h xs ys R S
  have := ok p
  omega

private theorem pay (xs : List α) (ys : List β) (R : α → β → Prop) (p D : α → Prop) :
    count (select xs D) p ≤ loss (select xs D) ys R (near xs R p) := by
  have e := test (select xs D) ys R (near xs R p) p
  have z : (fun y => ¬near xs R p y ∧ near (select xs D) R p y) = (fun _ => False) := by
    funext y
    apply propext
    refine ⟨?_,False.elim⟩
    rintro ⟨a,x,m,b,c⟩
    exact a ⟨x,(mem_select.mp m).1,b,c⟩
  rw [z,count_false,Nat.zero_add] at e
  exact e

theorem exact_iff (h : Partition A B C) :
    Condition xs ys R d ↔ ∀ S, demand xs ys R A B C S ≤ count ys S + d := by
  refine ⟨demand_le h,?_⟩
  intro r p
  have a := total xs h p p p
  have e : (fun x => (A x ∧ p x) ∨ (B x ∧ p x) ∨ (C x ∧ p x)) = p := by
    funext x
    have := h x
    apply propext
    grind
  rw [e] at a
  rw [← a]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (pay xs ys R p A) (pay xs ys R p B))
    (pay xs ys R p C)) (r _)

theorem exact_witness (h : Partition A B C) (xs : List α) (ys : List β) (R : α → β → Prop) :
    ∃ S, demand xs ys R A B C S = count ys S + defect xs ys R := by
  obtain ⟨p,t⟩ := defect_attained xs ys R
  let S := near xs R p
  refine ⟨S,Nat.le_antisymm (demand_le h (defect_condition _ _ _) _) ?_⟩
  rw [show count ys S + defect xs ys R = count xs p from t.symm]
  have a := total xs h p p p
  have e : (fun x => (A x ∧ p x) ∨ (B x ∧ p x) ∨ (C x ∧ p x)) = p := by
    funext x
    have := h x
    apply propext
    grind
  rw [e] at a
  rw [← a]
  exact Nat.add_le_add (Nat.add_le_add (pay xs ys R p A) (pay xs ys R p B)) (pay xs ys R p C)

end GuardStrips.Hall.Drain
