import GuardStrips.HallDefect

/-! # Releasing one blocked hole

`loss S` counts unmatched requests when all holes of S are unavailable.
This function is supermodular. Thus a hole which cannot save a request
in a given sector cannot do so after more holes are released. -/
namespace GuardStrips.Hall.Drain
variable {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop}
  {S T : β → Prop} {y : β}

def drop (S : β → Prop) (y : β) := fun z => S z ∧ z ≠ y

noncomputable def loss (xs : List α) (ys : List β) (R : α → β → Prop) (S : β → Prop) :=
  defect xs (select ys (fun z => ¬S z)) R

def pivot (xs : List α) (ys : List β) (R : α → β → Prop) (S : β → Prop) (y : β) :=
  loss xs ys R (drop S y) < loss xs ys R S

theorem test (xs : List α) (ys : List β) (R : α → β → Prop) (S : β → Prop) (p : α → Prop) :
    count xs p ≤ count ys (fun z => ¬S z ∧ near xs R p z) + loss xs ys R S := by
  rw [← count_select]
  exact defect_condition _ _ _ p

theorem worst (xs : List α) (ys : List β) (R : α → β → Prop) (S : β → Prop) :
    ∃ p, count xs p = count ys (fun z => ¬S z ∧ near xs R p z) + loss xs ys R S := by
  obtain ⟨p,e⟩ := defect_attained xs (select ys (fun z => ¬S z)) R
  exact ⟨p,by rw [← count_select];exact e⟩

theorem mono (h : ∀ z ∈ ys, S z → T z) :
    loss xs ys R S ≤ loss xs ys R T := by
  obtain ⟨p,e⟩ := worst xs ys R S
  have a := test xs ys R T p
  have b : count ys (fun z => ¬T z ∧ near xs R p z) ≤ count ys (fun z => ¬S z ∧ near xs R p z) :=
    count_mono (fun z m t => ⟨mt (h z m) t.1,t.2⟩)
  omega

theorem pivot_incident (h : pivot xs ys R S y) :
    ∃ x ∈ xs, R x y := by
  obtain ⟨p,e⟩ := worst xs ys R S
  have a := test xs ys R (drop S y) p
  apply Classical.byContradiction
  intro no
  have b : count ys (fun z => ¬drop S y z ∧ near xs R p z) ≤
      count ys (fun z => ¬S z ∧ near xs R p z) := by
    apply count_mono
    rintro z _ ⟨d,x,m,v,r⟩
    exact ⟨fun u => d ⟨u,fun l => no ⟨x,m,l ▸ r⟩⟩,x,m,v,r⟩
  unfold pivot at h
  omega

theorem pivot_step (hy : ys.Nodup) (h : pivot xs ys R S y) :
    loss xs ys R S = loss xs ys R (drop S y) + 1 := by
  obtain ⟨p,e⟩ := worst xs ys R S
  have a := test xs ys R (drop S y) p
  let u := fun z => ¬drop S y z ∧ near xs R p z
  have b := count_split ys (fun z => z=y) u
  have l : select ys (fun z => z=y) ⊆ [y] :=
    fun z m => List.mem_singleton.mpr (mem_select.mp m).2
  have h1 : count (select ys (fun z => z=y)) u ≤ 1 :=
    Nat.le_trans (count_le _ _) ((select_nodup hy _).length_le_of_subset l)
  have h2 : count (select ys (fun z => ¬z=y)) u ≤
      count ys (fun z => ¬S z ∧ near xs R p z) := by
    rw [count_select]
    exact count_mono (fun _ _ r => ⟨fun v => r.2.1 ⟨v,r.1⟩,r.2.2⟩)
  unfold pivot at h
  unfold u at b h1 h2
  omega

private theorem lattice (xs : List α) (p q : α → Prop) :
    count xs p + count xs q =
      count xs (fun x => p x ∨ q x) + count xs (fun x => p x ∧ q x) := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons,count_cons]
    by_cases a : p x <;> by_cases b : q x <;> simp [a,b] <;> omega

theorem supermodular (xs : List α) (ys : List β) (R : α → β → Prop) (S T : β → Prop) :
    loss xs ys R S + loss xs ys R T ≤
      loss xs ys R (fun z => S z ∨ T z) + loss xs ys R (fun z => S z ∧ T z) := by
  obtain ⟨p,e⟩ := worst xs ys R S
  obtain ⟨q,f⟩ := worst xs ys R T
  have l := lattice xs p q
  have a := test xs ys R (fun z => S z ∨ T z) (fun x => p x ∨ q x)
  have b := test xs ys R (fun z => S z ∧ T z) (fun x => p x ∧ q x)
  have c :
      count ys (fun z => ¬(S z ∨ T z) ∧ near xs R (fun x => p x ∨ q x) z) +
      count ys (fun z => ¬(S z ∧ T z) ∧ near xs R (fun x => p x ∧ q x) z) ≤
      count ys (fun z => ¬S z ∧ near xs R p z) + count ys (fun z => ¬T z ∧ near xs R q z) := by
    clear e f a b
    classical
    induction ys with
    | nil => simp
    | cons z ys ih =>
      rw [count_cons,count_cons,count_cons,count_cons]
      have m : near xs R (fun x => p x ∨ q x) z → near xs R p z ∨ near xs R q z := by
        rintro ⟨x,u,h|h,r⟩
        · exact .inl ⟨x,u,h,r⟩
        · exact .inr ⟨x,u,h,r⟩
      have n : near xs R (fun x => p x ∧ q x) z → near xs R p z ∧ near xs R q z := by
        rintro ⟨x,u,h,r⟩
        exact ⟨⟨x,u,h.1,r⟩,⟨x,u,h.2,r⟩⟩
      split <;> split <;> split <;> split <;> grind
  omega

theorem pivot_mono (h : ∀ z, S z → T z) (hy : S y) (e : pivot xs ys R S y) :
    pivot xs ys R T y := by
  have a := supermodular xs ys R S (drop T y)
  have b : (fun z => S z ∨ drop T y z) = T := by
    funext z
    apply propext
    unfold drop
    grind
  have c : (fun z => S z ∧ drop T y z) = drop S y := by
    funext z
    apply propext
    unfold drop
    grind
  rw [b,c] at a
  unfold pivot at e ⊢
  omega

end GuardStrips.Hall.Drain
