import GuardStrips.DrainPath

/-! # In a circuit the shared separator cannot be thinned

For a circuit on the whole left shore every overloaded deletion set
contains *all* holes shared by sectors. Conversely precisely this set is
overloaded by one and every one of its members is doubly pivotal.
Isolated right vertices are harmless. -/
namespace GuardStrips.Hall.Drain
variable {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop}
  {A B C : α → Prop} {S : β → Prop} {y : β}

def common (xs : List α) (ys : List β) (R : α → β → Prop)
    (A B C : α → Prop) (y : β) :=
  y ∈ ys ∧ touches xs R A B C (fun _ => True) y

theorem shared (hy : y ∈ ys) (u : contested xs ys R A B C S y) : common xs ys R A B C y := by
  have incident (X : List α) (e : pivot X ys R S y) : near X R (fun _ => True) y := by
    obtain ⟨x,m,r⟩ := pivot_incident e
    exact ⟨x,m,trivial,r⟩
  refine ⟨hy,?_⟩
  rcases u with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨incident _ a,incident _ b⟩
  · exact .inr (.inl ⟨incident _ a,incident _ b⟩)
  · exact .inr (.inr ⟨incident _ a,incident _ b⟩)

theorem indispensable (h : Partition A B C) (c : Circuit xs ys R (fun _ => True))
    (over : count ys S < demand xs ys R A B C S) :
    ∀ z, common xs ys R A B C z → S z := by
  obtain ⟨p,e⟩ := witness h xs ys R S
  have all (x : α) (m : x ∈ xs) : p x := by
    apply Classical.byContradiction
    intro u
    have := c.below p (fun _ _ _ => trivial) ⟨x,m,trivial,u⟩
    omega
  have sub (D : α → Prop) (z : β) (m : near (select xs D) R (fun _ => True) z) :
      near (select xs D) R p z := by
    obtain ⟨x,xm,_,r⟩ := m
    exact ⟨x,xm,all x (mem_select.mp xm).1,r⟩
  intro z a
  apply Classical.byContradiction
  intro no
  have pos : 0 < count ys (fun y => ¬S y ∧ touches xs R A B C p y) := by
    refine count_pos.mpr ⟨z,a.1,no,?_⟩
    rcases a.2 with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨sub _ _ u,sub _ _ v⟩
    · exact .inr (.inl ⟨sub _ _ u,sub _ _ v⟩)
    · exact .inr (.inr ⟨sub _ _ u,sub _ _ v⟩)
  have k : count ys (near xs R (fun _ => True)) ≤ count ys (near xs R p) := by
    apply count_mono
    rintro _ _ ⟨x,m,_,i⟩
    exact ⟨x,m,all x m,i⟩
  have u : count xs p ≤ count xs (fun _ => True) := count_mono (fun _ _ _ => trivial)
  have := c.balance
  omega

theorem unit (c : Circuit xs ys R (fun _ => True)) : defect xs ys R = 1 := by
  have a : defect xs ys R ≤ 1 := by
    apply defect_le_iff.mpr
    intro p
    by_cases bad : ∃ x ∈ xs, ¬p x
    · obtain ⟨x,m,b⟩ := bad
      have := c.below p (fun _ _ _ => trivial) ⟨x,m,trivial,b⟩
      omega
    have k : count ys (near xs R (fun _ => True)) ≤ count ys (near xs R p) := by
      apply count_mono
      rintro _ _ ⟨x,m,_,i⟩
      exact ⟨x,m,Classical.byContradiction (fun e => bad ⟨x,m,e⟩),i⟩
    have u : count xs p ≤ count xs (fun _ => True) := count_mono (fun _ _ _ => trivial)
    have := c.balance
    omega
  have b := mt defect_le_iff.mp c.witness
  omega

theorem entire (h : Partition A B C) (hy : ys.Nodup) (c : Circuit xs ys R (fun _ => True)) :
    let U := common xs ys R A B C
    demand xs ys R A B C U = count ys U + 1 ∧
    (∀ y, U y → contested xs ys R A B C U y) ∧
    ∀ k, kernel xs ys R A B C (k+1) = U := by
  obtain ⟨S,e,m,r⟩ := rigid h hy xs R
  rw [unit c] at e
  have t := indispensable h c (S:=S) (by omega)
  have eq : common xs ys R A B C = S :=
    funext fun y => propext ⟨t y,fun a => shared (m y a) (r y a)⟩
  dsimp only
  rw [eq]
  refine ⟨e,r,?_⟩
  intro k
  funext y
  apply propext
  refine ⟨?_,survives m r (k+1) y⟩
  have mem (i : Nat) (a : kernel xs ys R A B C i y) : y ∈ ys := by
    induction i with
    | zero => exact a
    | succ i ih => exact ih a.1
  exact fun a => t y (shared (mem _ a) a.2)

end GuardStrips.Hall.Drain
