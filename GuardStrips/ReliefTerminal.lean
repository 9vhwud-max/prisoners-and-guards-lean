import GuardStrips.ReliefCircuit

/-! # Completing an arbitrary initial assignment

The terminal condition is pointwise: no missed request has an escape.
The union calculation proves exact optimality, even with many failed
roots whose alternating closures intersect.
-/
namespace GuardStrips.Hall.Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P S : α → Prop} {F G : α → β}

theorem start [Nonempty β] (hx : xs.Nodup) (hy : ys.Nodup)
    (h : Condition (select xs P) ys R 0) : ∃ F, Route xs ys R P F := by
  obtain ⟨F,a,b⟩ := perfect (select_nodup hx _) hy h
  exact ⟨F,fun x hx p => a _ (mem_select.mpr ⟨hx,p⟩),
    fun x hx p z hz q => b _ (mem_select.mpr ⟨hx,p⟩) _ (mem_select.mpr ⟨hz,q⟩)⟩

structure Terminal (xs : List α) (ys : List β) (R : α → β → Prop)
    (P : α → Prop) (F : α → β) : Prop extends Route xs ys R P F where
  stuck : ∀ r ∈ xs, ¬P r → ¬Escape xs ys R P F r

/-- Finite sequences of insertions. Each step must have an actual
alternating escape and may only change values inside the reached set. -/
inductive Runs (xs : List α) (ys : List β) (R : α → β → Prop) :
    (α → Prop) → (α → β) → (α → Prop) → (α → β) → Prop where
  | nil {P : α → Prop} {F : α → β} (m : Route xs ys R P F) : Runs xs ys R P F P F
  | step {P S : α → Prop} {F G H : α → β} {r : α} (m : Route xs ys R P F)
      (mem : r ∈ xs) (miss : ¬P r) (go : Escape xs ys R P F r)
      (stay : ∀ i, ¬Reach xs R P F r i → H i = F i)
      (more : Runs xs ys R (add P r) H S G) : Runs xs ys R P F S G

theorem Runs.keeps (run : Runs xs ys R P F S G) (x : α) (p : P x) : S x := by
  induction run with
  | nil => exact p
  | step _ _ _ _ _ _ ih => exact ih (.inl p)

private theorem decrease {r : α} (hr : r ∈ xs) (np : ¬ P r) :
    count xs (fun x => ¬ add P r x) < count xs (fun x => ¬P x) := by
  let a := fun x => ¬ add P r x
  let b := fun x => ¬P x
  have u := count_split xs a b
  rw [count_select,count_select] at u
  have v : count xs a ≤ count xs (fun x => a x ∧ b x) :=
    count_mono (fun _ _ h => ⟨h,fun d => h (.inl d)⟩)
  have t : 0 < count xs (fun x => ¬a x ∧ b x) :=
    count_pos.mpr ⟨r,hr,fun d => d (.inr rfl),np⟩
  change count xs a < count xs b
  omega

theorem complete (m : Route xs ys R P F) :
    ∃ S G, Runs xs ys R P F S G ∧ Terminal xs ys R S G := by
  generalize e : count xs (fun x => ¬P x) = n
  induction n using Nat.strongRecOn generalizing P F with
  | ind n ih =>
    by_cases go : ∃ r ∈ xs, ¬P r ∧ Escape xs ys R P F r
    · obtain ⟨r,mr,np,a⟩ := go
      obtain ⟨H,h,b⟩ := augment m a
      obtain ⟨S,G,t,u⟩ := ih _ (show count xs (fun x => ¬add P r x)<n by
        rw [← e]; exact decrease mr np) h rfl
      exact ⟨S,G,.step m mr np a b t,u⟩
    · exact ⟨P,F,.nil m,m,fun x hx np a => go ⟨x,hx,np,a⟩⟩

theorem Route.upper (m : Route xs ys R P F) (hx : xs.Nodup) :
    defect xs ys R ≤ count xs (fun x => ¬P x) := by
  apply defect_le_iff.mpr
  intro Q
  rw [← count_split xs P Q,count_select,count_select]
  apply Nat.add_le_add
  · refine Nat.le_trans (m.cut hx (fun _ _ h => h.1)) (count_mono ?_)
    rintro y _ ⟨x,a,⟨_,q⟩,b⟩
    exact ⟨x,a,q,b⟩
  · exact count_mono (fun _ _ h => h.1)

theorem Terminal.exact_loss (t : Terminal xs ys R P F) (hx : xs.Nodup) (hy : ys.Nodup) :
    defect xs ys R = count xs (fun x => ¬P x) := by
  apply Nat.le_antisymm (t.toRoute.upper hx)
  have a := balance hx hy t.toRoute (T:=fun x => ¬P x) (fun _ _ h => h) t.stuck
  have b := defect_condition xs ys R (patch xs R P F (fun x => ¬P x))
  omega

/-- One may start, for example, with an entire matched region. -/
theorem Terminal.hall_iff (t : Terminal xs ys R P F) (hx : xs.Nodup) (hy : ys.Nodup) :
    Condition xs ys R 0 ↔ ∀ x ∈ xs, P x := by
  rw [← defect_le_iff,t.exact_loss hx hy]
  constructor
  · intro h x hx
    exact Classical.byContradiction (fun np => Nat.not_lt_of_le h
      (count_pos.mpr ⟨x,hx,np⟩))
  · intro h
    exact Nat.le_of_not_lt (fun e => by
      obtain ⟨x,m,np⟩ := count_pos.mp e
      exact np (h x m))

theorem Terminal.circuit (t : Terminal xs ys R P F) (hx : xs.Nodup) (hy : ys.Nodup)
    (r : α) (hr : r ∈ xs) (np : ¬P r) : Circuit xs ys R (Reach xs R P F r) :=
  fundamental hx hy t.toRoute hr np (t.stuck r hr np)

theorem terminal [Nonempty β] (xs : List α) (ys : List β) (R : α → β → Prop) :
    ∃ P F, Terminal xs ys R P F := by
  let G := fun _ : α => Classical.choice ‹Nonempty β›
  have m : Route xs ys R (fun _ => False) G :=
    ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩
  obtain ⟨P,F,_,t⟩ := complete m
  exact ⟨P,F,t⟩

end GuardStrips.Hall.Relief
