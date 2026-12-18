import GuardStrips.HallFinite

/-! # The exact Hall defect and unweighted bipartite duality

The largest shortfall of a left subset is attained and equals the
minimum number of unpaired left vertices. Taking the complement of an
attaining subset and adjoining its neighbours gives a minimum vertex
cover and hence the finite Kőnig equality. -/
namespace GuardStrips.Hall

universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {d : Nat}

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ t, P t → k ≤ t := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ P m
    · obtain ⟨m,e,t⟩ := smaller
      exact ih m e t
    · exact ⟨n,h,fun t ht => Nat.le_of_not_gt (fun e => smaller ⟨t,e,ht⟩)⟩

private theorem existence (xs : List α) (ys : List β) (R : α → β → Prop) :
    ∃ d, Condition xs ys R d ∧ ∀ t, Condition xs ys R t → d ≤ t :=
  least _ xs.length (fun p => Nat.le_trans (count_le xs p) (Nat.le_add_left _ _))

noncomputable def defect (xs : List α) (ys : List β) (R : α → β → Prop) :=
  Classical.choose (existence xs ys R)

theorem defect_condition (xs : List α) (ys : List β) (R : α → β → Prop) :
    Condition xs ys R (defect xs ys R) :=
  (Classical.choose_spec (existence xs ys R)).1

theorem defect_le_iff : defect xs ys R ≤ d ↔ Condition xs ys R d := by
  constructor
  · intro h p
    exact Nat.le_trans (defect_condition xs ys R p) (Nat.add_le_add_left h _)
  · exact (Classical.choose_spec (existence xs ys R)).2 d

theorem defect_le (xs : List α) (ys : List β) (R : α → β → Prop) :
    defect xs ys R ≤ xs.length :=
  defect_le_iff.mpr fun p => Nat.le_trans (count_le xs p) (Nat.le_add_left _ _)

theorem defect_attained (xs : List α) (ys : List β) (R : α → β → Prop) :
    ∃ p, count xs p = count ys (near xs R p) + defect xs ys R := by
  by_cases z : defect xs ys R = 0
  · have e : near xs R (fun _ => False) = (fun _ => False) := by
      funext y
      simp [near]
    exact ⟨fun _ => False,by rw [e,z,count_false,count_false]⟩
  · have h : ¬ Condition xs ys R (defect xs ys R-1) :=
      fun c => by have := defect_le_iff.mpr c; omega
    obtain ⟨p,e⟩ := Classical.not_forall.mp h
    have := defect_condition xs ys R p
    exact ⟨p,by omega⟩

/-- Count actual unmatched vertices, not merely the stated allowance. -/
noncomputable def Matching.missed (m : Matching xs ys R d) :=
  count xs (fun x => m.pick x = none)

theorem defect_lower (hx : xs.Nodup) (m : Matching xs ys R d) :
    defect xs ys R ≤ m.missed := by
  let exactBudget : Matching xs ys R m.missed := ⟨m.pick,m.valid,m.inj,Nat.le_refl _⟩
  exact defect_le_iff.mpr (exactBudget.condition hx)

theorem least_missed (hx : xs.Nodup) (hy : ys.Nodup) (R : α → β → Prop) :
    ∃ m : Matching xs ys R (defect xs ys R), m.missed = defect xs ys R := by
  obtain ⟨m⟩ := hall hx hy (defect_condition xs ys R)
  exact ⟨m,Nat.le_antisymm m.loss (defect_lower hx m)⟩

/-- Every related pair has at least one endpoint in the cover. -/
def Cover (xs : List α) (ys : List β) (R : α → β → Prop)
    (p : α → Prop) (q : β → Prop) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, R x y → p x ∨ q y

theorem cover_bound {p : α → Prop} {q : β → Prop} (c : Cover xs ys R p q) :
    xs.length ≤ count xs p + count ys q + defect xs ys R := by
  have e : count ys (near xs R (fun x => ¬p x)) ≤ count ys q := by
    apply count_mono
    rintro y hy ⟨x,hx,off,adj⟩
    exact (c x hx y hy adj).resolve_left off
  have := count_complement xs p
  have := defect_condition xs ys R (fun x => ¬p x)
  omega

theorem least_cover (xs : List α) (ys : List β) (R : α → β → Prop) :
    ∃ p q, Cover xs ys R p q ∧ count xs p + count ys q + defect xs ys R = xs.length := by
  obtain ⟨a,tight⟩ := defect_attained xs ys R
  refine ⟨fun x => ¬a x,near xs R a,?_,?_⟩
  · intro x hx y _ r
    by_cases on : a x
    · exact .inr ⟨x,hx,on,r⟩
    · exact .inl on
  · have := count_complement xs a
    omega

/-- The displayed matching and vertex cover simultaneously attain
their respective optima. -/
theorem konig (hx : xs.Nodup) (hy : ys.Nodup) (R : α → β → Prop) :
    ∃ m : Matching xs ys R (defect xs ys R), ∃ p q,
      Cover xs ys R p q ∧
      count xs (fun x => m.pick x ≠ none) = count xs p + count ys q ∧
      (∀ d (g : Matching xs ys R d),
        count xs (fun x => g.pick x ≠ none) ≤ count xs p + count ys q) ∧
      (∀ a b, Cover xs ys R a b → count xs p + count ys q ≤ count xs a + count ys b) := by
  obtain ⟨m,e⟩ := least_missed hx hy R
  obtain ⟨p,q,c,t⟩ := least_cover xs ys R
  have sum {d : Nat} (g : Matching xs ys R d) :
      g.missed + count xs (fun x => g.pick x ≠ none) = xs.length :=
    count_complement xs (fun x => g.pick x = none)
  refine ⟨m,p,q,c,?_,?_,?_⟩
  · have := sum m
    omega
  · intro d g
    have := sum g
    have := defect_lower hx g
    omega
  · intro a b h
    have := cover_bound h
    omega

end GuardStrips.Hall
