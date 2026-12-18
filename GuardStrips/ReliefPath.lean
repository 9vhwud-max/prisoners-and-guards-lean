import GuardStrips.HallCircuit
import GuardStrips.HallDefect

/-! # Moving a vacant request along an alternating walk

A route is injective only on its paid domain. A step follows an edge to
a hole and then the reverse assignment to its owner. The first-hit
induction below cuts loops out of the walk: a pivot never disturbs a
prescribed forbidden set before hitting it. In particular, the argument
is valid for an arbitrary starting assignment, not just a maximum one.
-/
namespace GuardStrips.Hall.Relief

universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P : α → Prop} {F : α → β} {r z : α}

structure Route (xs : List α) (ys : List β) (R : α → β → Prop)
    (P : α → Prop) (F : α → β) : Prop where
  pay : ∀ x ∈ xs, P x → F x ∈ ys ∧ R x (F x)
  inj : ∀ x ∈ xs, P x → ∀ z ∈ xs, P z → F x = F z → x = z

def Used (xs : List α) (P : α → Prop) (F : α → β) (y : β) :=
  ∃ x ∈ xs, P x ∧ F x = y

inductive Reach (xs : List α) (R : α → β → Prop) (P : α → Prop)
    (F : α → β) (r : α) : α → Prop where
  | root : Reach xs R P F r r
  | next {x z} (walk : Reach xs R P F r x)
      (mem : z ∈ xs) (paid : P z) (edge : R x (F z)) : Reach xs R P F r z

theorem Reach.mem (h : Reach xs R P F r z) (hr : r ∈ xs) : z ∈ xs := by
  cases h with
  | root => exact hr
  | next _ m _ _ => exact m

theorem Reach.status (h : Reach xs R P F r z) : P z ∨ z=r := by
  cases h with
  | root => exact .inr rfl
  | next _ _ p _ => exact .inl p

def Escape (xs : List α) (ys : List β) (R : α → β → Prop)
    (P : α → Prop) (F : α → β) (r : α) :=
  ∃ y ∈ ys, near xs R (Reach xs R P F r) y ∧ ¬Used xs P F y

def add (P : α → Prop) (r : α) := fun x => P x ∨ x=r

/-- Drop the pivot instead of the initial root. -/
def shifted (P : α → Prop) (r z : α) := fun x => (P x ∨ x=r) ∧ x≠z

structure Turn (xs : List α) (ys : List β) (R : α → β → Prop)
    (P : α → Prop) (F : α → β) (r z : α) (G : α → β) : Prop where
  route : Route xs ys R (shifted P r z) G
  old : ∀ y, Used xs (shifted P r z) G y → Used xs P F y
  off : ∀ x, ¬Reach xs R P F r x → G x = F x

private theorem first_hit (m : Route xs ys R P F) (h : Reach xs R P F r z)
    (avoid : α → Prop) :
    ∃ a G, Reach xs R P F r a ∧ (a=z ∨ avoid a) ∧ Turn xs ys R P F r a G ∧
      ∀ x, avoid x → G x = F x := by
  classical
  induction h generalizing avoid with
  | root =>
    have sub : ∀ x, shifted P r r x → P x := fun _ b => b.1.resolve_right b.2
    refine ⟨r,F,.root,.inl rfl,⟨⟨fun x hx p => m.pay x hx (sub x p),?_⟩,?_,
      fun _ _ => rfl⟩,fun _ _ => rfl⟩
    · exact fun x hx p z hz q => m.inj x hx (sub x p) z hz (sub z q)
    · rintro y ⟨x,hx,p,e⟩
      exact ⟨x,hx,sub x p,e⟩
  | @next x w walk hw pw e ih =>
    obtain ⟨a,G,ha,k,t,keep⟩ := ih (fun i => avoid i ∨ i=w)
    have fixed : ∀ i, avoid i → G i = F i := fun i h => keep i (.inl h)
    by_cases done : a=w ∨ avoid a
    · exact ⟨a,G,ha,done,t,fixed⟩
    have ax := k.resolve_right (fun h => done (h.elim Or.inr Or.inl))
    subst a
    have gw := keep w (.inr rfl)
    let H (i : α) := if i=x then F w else G i
    have old {i : α} (hi : i ∈ xs) (p : shifted P r w i) (u : i≠x) :
        H i = G i ∧ H i ≠ F w ∧ shifted P r x i := by
      have v : shifted P r x i := ⟨p.1,u⟩
      rw [show H i = G i from ite_eq_right u]
      exact ⟨rfl,fun eq => p.2 (t.route.inj i hi v w hw
        ⟨.inl pw,fun d => done (.inl d.symm)⟩ (eq.trans gw.symm)),v⟩
    have step : H x = F w := ite_eq_left rfl
    refine ⟨w,H,.next walk hw pw e,.inl rfl,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
    · intro i hi p
      by_cases u : i=x
      · subst i; rw [step]; exact ⟨(m.pay w hw pw).1,e⟩
      obtain ⟨eq,_,v⟩ := old hi p u
      rw [eq]
      exact t.route.pay i hi v
    · intro i hi p j hj q eq
      by_cases u : i=x
      · subst i
        by_cases v : j=x
        · exact v.symm
        exact False.elim ((old hj q v).2.1 (eq.symm.trans step))
      by_cases v : j=x
      · subst j; exact False.elim ((old hi p u).2.1 (eq.trans step))
      obtain ⟨l,_,s⟩ := old hi p u
      obtain ⟨b,_,d⟩ := old hj q v
      exact t.route.inj _ hi s _ hj d (l.symm.trans (eq.trans b))
    · rintro y ⟨i,hi,p,rfl⟩
      by_cases u : i=x
      · subst i; exact ⟨w,hw,pw,step.symm⟩
      obtain ⟨eq,_,v⟩ := old hi p u
      exact t.old _ ⟨i,hi,v,eq.symm⟩
    · intro i k
      have ne : i≠x := fun d => k (d.symm ▸ walk)
      exact (show H i = G i from ite_eq_right ne).trans (t.off i k)
    · intro i h
      have ne : i≠x := fun d => done (.inr (d ▸ h))
      exact (show H i = G i from ite_eq_right ne).trans (fixed i h)

theorem pivot (m : Route xs ys R P F) (h : Reach xs R P F r z) :
    ∃ G, Turn xs ys R P F r z G := by
  obtain ⟨a,G,_,eq,t,_⟩ := first_hit m h (fun _ => False)
  obtain rfl := eq.resolve_right id
  exact ⟨G,t⟩

/-- A free endpoint allows an extension changing only the alternating
closure of the initial request. -/
theorem augment (m : Route xs ys R P F) (h : Escape xs ys R P F r) :
    ∃ G, Route xs ys R (add P r) G ∧ ∀ x, ¬Reach xs R P F r x → G x = F x := by
  classical
  obtain ⟨y,hy,⟨z,_,a,e⟩,free⟩ := h
  obtain ⟨G,t⟩ := pivot m a
  let H (i : α) := if i=z then y else G i
  have top : H z = y := ite_eq_left rfl
  have stay {i : α} (hi : i ∈ xs) (p : add P r i) (u : i≠z) :
      H i = G i ∧ H i ≠ y := by
    rw [show H i = G i from ite_eq_right u]
    exact ⟨rfl,fun d => free (t.old _ ⟨i,hi,⟨p,u⟩,d⟩)⟩
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i hi p
    by_cases u : i=z
    · subst i; rw [top]; exact ⟨hy,e⟩
    rw [(stay hi p u).1]
    exact t.route.pay _ hi ⟨p,u⟩
  · intro i hi p j hj q eq
    by_cases u : i=z
    · subst i
      by_cases v : j=z
      · exact v.symm
      exact False.elim ((stay hj q v).2 (eq.symm.trans top))
    by_cases v : j=z
    · subst j; exact False.elim ((stay hi p u).2 (eq.trans top))
    exact t.route.inj _ hi ⟨p,u⟩ _ hj ⟨q,v⟩
      ((stay hi p u).1.symm.trans (eq.trans (stay hj q v).1))
  · intro i k
    have ne : i≠z := fun d => k (d.symm ▸ a)
    exact (show H i = G i from ite_eq_right ne).trans (t.off i k)

end GuardStrips.Hall.Relief
