import GuardStrips.ReliefTerminal

/-! # Disjoint deterministic traces to losses of another assignment

Fix a comparison injection G on S. Follow G forwards and the actual
assignment F backwards, stopping the first time S fails. For a terminal
assignment, every missed vertex gives such a trace. Different missed
vertices have disjoint traces, even if their full circuits overlap.
-/
namespace GuardStrips.Hall.Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P S : α → Prop} {F G : α → β} {r z : α}

inductive Thread (xs : List α) (P : α → Prop) (F : α → β)
    (S : α → Prop) (G : α → β) (r : α) : α → Prop where
  | root : Thread xs P F S G r r
  | next {x z} (prev : Thread xs P F S G r x)
      (s : S x) (mz : z ∈ xs) (paid : P z) (edge : F z = G x) : Thread xs P F S G r z

theorem Thread.mem (w : Thread xs P F S G r z) (hr : r ∈ xs) : z ∈ xs := by
  cases w with
  | root => exact hr
  | next _ _ m _ _ => exact m

theorem Thread.reach (w : Thread xs P F S G r z) (hr : r ∈ xs)
    (b : Route xs ys R S G) : Reach xs R P F r z := by
  induction w with
  | root => exact .root
  | next prev s mz p e ih =>
    exact .next ih mz p (e.symm ▸ (b.pay _ (prev.mem hr) s).2)

/-- No two traces meet even at an intermediate request. Shared middle
holes are impossible as well, since G has unique preimages on S. -/
theorem Thread.disjoint (b : Route xs ys R S G)
    {q : α} (hr : r ∈ xs) (np : ¬P r) (hq : q ∈ xs) (nq : ¬P q)
    (w : Thread xs P F S G r z) (v : Thread xs P F S G q z) : r=q := by
  induction w with
  | root =>
    cases v with
    | root => rfl
    | next _ _ _ p _ => exact False.elim (np p)
  | next prev s _ p e ih =>
    cases v with
    | root => exact False.elim (nq p)
    | next a u _ _ i =>
      have eq := b.inj _ (a.mem hq) u _ (prev.mem hr) s (i.symm.trans e)
      exact ih (eq ▸ a)

/-- A deterministic trace cannot run forever within the paid domain
of G: its image would fit inside the F image of the same trace minus
the root. -/
theorem end_thread (hx : xs.Nodup) (hy : ys.Nodup)
    (b : Route xs ys R S G) (hr : r ∈ xs) (np : ¬P r)
    (stop : ¬Escape xs ys R P F r) :
    ∃ z ∈ xs, Thread xs P F S G r z ∧ ¬S z := by
  apply Classical.byContradiction
  intro no
  let A := Thread xs P F S G r
  let L := fun i j => G i=j
  have sub : ∀ i ∈ xs, A i → S i :=
    fun i mi a => Classical.byContradiction (fun u => no ⟨i,mi,a,u⟩)
  have m : Route xs ys L S G :=
    ⟨fun x h s => ⟨(b.pay x h s).1,rfl⟩, b.inj⟩
  have narrow : select ys (near xs L A) ⊆ (select xs (fun i => P i ∧ A i)).map F := by
    intro y my
    obtain ⟨hy,⟨x,mx,a,e⟩⟩ := mem_select.mp my
    change G x = y at e
    subst y
    have t : Used xs P F (G x) := Classical.byContradiction (fun free =>
      stop ⟨G x,hy,⟨x,mx,a.reach hr b,(b.pay x mx (sub _ mx a)).2⟩,free⟩)
    obtain ⟨z,mz,p,d⟩ := t
    exact List.mem_map.mpr ⟨z,mem_select.mpr ⟨mz,p,.next a (sub _ mx a) mz p d⟩,d⟩
  have a := (select_nodup hy _).length_le_of_subset narrow
  rw [List.length_map] at a
  have h : count xs A ≤ count xs (fun i => P i ∧ A i) :=
    Nat.le_trans (m.cut hx sub) a
  have q := count_split xs P A
  rw [count_select,count_select] at q
  have u : 0<count xs (fun i => ¬P i ∧ A i) := count_pos.mpr ⟨r,hr,np,.root⟩
  omega

/-- Injection of the exact deficit into the uncovered requests of any
comparison injection, using only edges in their own circuits. -/
theorem Terminal.threads (t : Terminal xs ys R P F) (hx : xs.Nodup) (hy : ys.Nodup)
    (b : Route xs ys R S G) :
    ∃ L : α → α, (∀ r ∈ xs, ¬P r → L r ∈ xs ∧ Thread xs P F S G r (L r) ∧
      ¬S (L r) ∧ Reach xs R P F r (L r)) ∧
      (∀ r ∈ xs, ¬P r → ∀ q ∈ xs, ¬P q → L r = L q → r=q) := by
  classical
  have w : ∀ r, ∃ z, r ∈ xs → ¬P r → z ∈ xs ∧ Thread xs P F S G r z ∧
      ¬S z ∧ Reach xs R P F r z := by
    intro r
    by_cases h : r ∈ xs ∧ ¬P r
    · obtain ⟨z,mz,d,u⟩ := end_thread hx hy b h.1 h.2 (t.stuck r h.1 h.2)
      exact ⟨z,fun _ _ => ⟨mz,d,u,d.reach h.1 b⟩⟩
    exact ⟨r,fun mr np => False.elim (h ⟨mr,np⟩)⟩
  let L := fun r => Classical.choose (w r)
  have out := fun r => Classical.choose_spec (w r)
  refine ⟨L,out,?_⟩
  intro r hr u q hq v e
  have d : Thread xs P F S G r (L r) := (out r hr u).2.1
  rw [e] at d
  exact Thread.disjoint b hr u hq v d (out q hq v).2.1

end GuardStrips.Hall.Relief
