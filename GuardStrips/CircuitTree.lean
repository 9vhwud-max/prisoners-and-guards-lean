import GuardStrips.ReliefCircuit

/-! # A shortest alternating spanning tree for each near-perfect route

Vertices are requests. Each nonroot child x supplies one distinct
hole pay(x) and a parent incident with it. The depth increases by
exactly one along each tree edge. Even incidences *not* selected
in the tree can advance by at most one step in the forward direction.
This last condition will give exact neighbourhoods of balls. -/
namespace GuardStrips.Hall
open Relief
universe u v
variable {α : Type u} {β : Type v}

structure CircuitTree (xs : List α) (ys : List β) (R : α → β → Prop) (r : α) where
  left : xs.Nodup
  right : ys.Nodup
  root : r ∈ xs
  pay : α → β
  route : Route xs ys R (fun x => x ≠ r) pay
  onto : ∀ y ∈ ys, ∃ x ∈ xs, x ≠ r ∧ pay x = y
  parent : α → α
  depth : α → Nat
  start : depth r = 0
  branch : ∀ x ∈ xs, x ≠ r →
    parent x ∈ xs ∧ R (parent x) (pay x) ∧ depth (parent x) + 1 = depth x
  shortest : ∀ x ∈ xs, x ≠ r → ∀ z ∈ xs, R z (pay x) → depth x ≤ depth z + 1

variable {xs : List α} {ys : List β} {R : α → β → Prop} {r : α} {F : α → β}
namespace CircuitTree

private inductive Path (xs : List α) (R : α → β → Prop) (F : α → β) (r : α) :
    α → Nat → Prop where
  | root : Path xs R F r r 0
  | step {z x : α} {d : Nat} (prev : Path xs R F r z d) (m : x ∈ xs)
      (ne : x ≠ r) (edge : R z (F x)) : Path xs R F r x (d+1)

private theorem Path.mem {x : α} {k : Nat} (a : Path xs R F r x k) (hr : r ∈ xs) :
    x ∈ xs := by
  cases a with
  | root => exact hr
  | step _ m _ _ => exact m

private theorem minimum {x : α} {k : Nat} (a : Path xs R F r x k) :
    ∃ d, Path xs R F r x d ∧ ∀ j, Path xs R F r x j → d ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ i, i < k ∧ Path xs R F r x i
    · obtain ⟨i,lt,w⟩ := h
      exact ih i lt w
    exact ⟨k,a,fun j w => Nat.le_of_not_gt (fun lt => h ⟨j,lt,w⟩)⟩

/-- Any matching missing the specified root extends to a tree,
without changing a single assignment. -/
theorem of_route (c : Circuit xs ys R (fun _ => True)) (hy : ys.Nodup)
    (cover : ∀ y ∈ ys, near xs R (fun _ => True) y) (hr : r ∈ xs)
    (m : Route xs ys R (fun x => x ≠ r) F) :
    ∃ T : CircuitTree xs ys R r, T.pay = F := by
  classical
  have cost : xs.length = ys.length + 1 := by
    have eq := c.balance
    rw [count_true,count_congr (q:=fun _ => True) (fun y h => iff_true_intro (cover y h)),
      count_true] at eq
    exact eq
  have stop : ¬ Escape xs ys R (fun x => x ≠ r) F r := by
    intro a
    obtain ⟨G,h,_⟩ := augment m a
    have q := h.cut c.nodup (Q:=fun _ => True) (fun x _ _ => or_comm.mp (Classical.em (x=r)))
    rw [count_true] at q
    have := count_le ys (near xs R (fun _ => True))
    omega
  have all (x : α) (mx : x ∈ xs) : Reach xs R (fun z => z ≠ r) F r x := by
    have turn : Route xs ys R (fun z => True ∧ z≠r) F :=
      ⟨fun a ma h => m.pay a ma h.2,fun a ma h b mb u => m.inj a ma h.2 b mb u.2⟩
    simpa only [true_and] using all_reached hy c hr trivial turn x mx trivial
  have onto (y : β) (my : y ∈ ys) : ∃ x ∈ xs, x ≠ r ∧ F x = y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨x,mx,_,h⟩ := cover y my
    exact stop ⟨y,my,⟨x,mx,all x mx,h⟩,no⟩
  have opt (x : α) : ∃ d, x ∈ xs →
      Path xs R F r x d ∧ ∀ j, Path xs R F r x j → d ≤ j := by
    by_cases mx : x ∈ xs
    · have h : ∃ j, Path xs R F r x j := by
        have w := all x mx
        clear mx
        induction w with
        | root => exact ⟨0,.root⟩
        | next _ a b e ih =>
          obtain ⟨_,v⟩ := ih
          exact ⟨_,.step v a b e⟩
      obtain ⟨d,w⟩ := minimum h.choose_spec
      exact ⟨d,fun _ => w⟩
    exact ⟨0,fun h => False.elim (mx h)⟩
  let d := fun x => Classical.choose (opt x)
  have path (x : α) (h : x ∈ xs) : Path xs R F r x (d x) :=
    (Classical.choose_spec (opt x) h).1
  have best (x : α) (h : x ∈ xs) : ∀ j, Path xs R F r x j → d x ≤ j :=
    (Classical.choose_spec (opt x) h).2
  have minimal (x : α) (h : x ∈ xs) (u : x ≠ r) (z : α) (a : z ∈ xs) (e : R z (F x)) :
      d x ≤ d z + 1 := best x h _ (.step (path z a) h u e)
  have prior (x : α) : ∃ z, x ∈ xs → x ≠ r →
      z ∈ xs ∧ R z (F x) ∧ d z + 1 = d x := by
    by_cases h : x ∈ xs ∧ x ≠ r
    · have a := path x h.1
      generalize e : d x = k at a
      cases a with
      | root => exact False.elim (h.2 rfl)
      | @step z _ j w mx u v =>
        have mz := w.mem hr
        have := best z mz j w
        have := minimal x mx u z mz v
        exact ⟨z,fun _ _ => ⟨mz,v,by omega⟩⟩
    exact ⟨r,fun m u => False.elim (h ⟨m,u⟩)⟩
  have zero := Nat.eq_zero_of_le_zero (best r hr 0 .root)
  exact ⟨⟨c.nodup,hy,hr,F,m,onto,fun x => Classical.choose (prior x),d,zero,
    fun x => Classical.choose_spec (prior x),minimal⟩,rfl⟩

end CircuitTree

theorem Circuit.tree [Nonempty β] (c : Circuit xs ys R (fun _ => True)) (hy : ys.Nodup)
    (cover : ∀ y ∈ ys, near xs R (fun _ => True) y) (hr : r ∈ xs) :
    Nonempty (CircuitTree xs ys R r) := by
  have sub := c.proper (fun x => x≠r) (fun _ _ _ => trivial) ⟨r,hr,trivial,fun h => h rfl⟩
  obtain ⟨F,pay,inj⟩ := perfect (select_nodup c.nodup _) hy sub
  have m : Route xs ys R (fun x => x ≠ r) F :=
    ⟨fun x a b => pay x (mem_select.mpr ⟨a,b⟩),
      fun x a b z u v => inj x (mem_select.mpr ⟨a,b⟩) z (mem_select.mpr ⟨u,v⟩)⟩
  obtain ⟨T,_⟩ := CircuitTree.of_route c hy cover hr m
  exact ⟨T⟩

end GuardStrips.Hall
