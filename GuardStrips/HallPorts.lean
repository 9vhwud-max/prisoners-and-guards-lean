import GuardStrips.HallFinite

/-! # Simultaneous coverage by alternating paths

One assignment covers the left shore; a reverse assignment covers the
prescribed ports of the right shore. Starting at uncovered ports, follow
the reverse edge and then the forward edge as long as the next site is
again a port. Switching just these paths preserves both requirements.
This argument does not require a bound on the lengths of the paths. -/
namespace GuardStrips.Hall
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {p : β → Prop}
open Classical

private inductive Path (xs : List α) (ys : List β) (p : β → Prop)
    (F : α → β) (G : β → α) : β → Prop where
  | start (y : β) (hy : y ∈ ys) (sel : p y) (free : ∀ x ∈ xs, F x ≠ y) : Path xs ys p F G y
  | next {y : β} (prev : Path xs ys p F G y)
      (hy : F (G y) ∈ ys) (sel : p (F (G y))) : Path xs ys p F G (F (G y))

theorem ports (F : α → β) (G : β → α)
    (left : ∀ x ∈ xs, F x ∈ ys ∧ R x (F x))
    (linj : ∀ x ∈ xs, ∀ z ∈ xs, F x = F z → x = z)
    (right : ∀ y ∈ ys, p y → G y ∈ xs ∧ R (G y) y)
    (rinj : ∀ y ∈ ys, p y → ∀ w ∈ ys, p w → G y = G w → y = w) :
    ∃ H : α → β, (∀ x ∈ xs, H x ∈ ys ∧ R x (H x)) ∧
      (∀ x ∈ xs, ∀ z ∈ xs, H x = H z → x = z) ∧
      (∀ y ∈ ys, p y → ∃ x ∈ xs, H x = y) := by
  let P := Path xs ys p F G
  have site {y : β} (q : P y) : y ∈ ys ∧ p y := by
    cases q with
    | start _ e t _ => exact ⟨e,t⟩
    | next _ e t => exact ⟨e,t⟩
  have back {y : β} (q : P y) := right y (site q).1 (site q).2
  let change (x : α) := ∃ y, P y ∧ G y = x
  let H (x : α) := if e : change x then Classical.choose e else F x
  have switched {x : α} (e : change x) : P (H x) ∧ G (H x) = x := by
    unfold H
    rw [dite_eq_left e]
    exact Classical.choose_spec e
  have kept {x : α} (e : ¬ change x) : H x = F x := by
    unfold H
    rw [dite_eq_right e]
  have unused {x : α} (hx : x ∈ xs) (e : ¬ change x) : ¬P (H x) := by
    rw [kept e]
    suffices ∀ y, P y → F x = y → False from fun t => this _ t rfl
    intro y t
    cases t with
    | start _ _ _ free => exact free x hx
    | @next z prev _ _ =>
      intro eq
      exact e ⟨z,prev,(linj x hx (G z) (back prev).1 eq).symm⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    by_cases e : change x
    · obtain ⟨t,u⟩ := switched e
      have rt := (back t).2
      rw [u] at rt
      exact ⟨(site t).1,rt⟩
    · rw [kept e]
      exact left x hx
  · intro x hx z hz eq
    by_cases a : change x
    · by_cases b : change z
      · exact (switched a).2.symm.trans ((congrArg G eq).trans (switched b).2)
      · exact False.elim (unused hz b (eq ▸ (switched a).1))
    · by_cases b : change z
      · exact False.elim (unused hx a (eq.symm ▸ (switched b).1))
      · rw [kept a,kept b] at eq
        exact linj _ hx _ hz eq
  · intro y hy sel
    by_cases t : P y
    · obtain ⟨u,e⟩ := switched (x:=G y) ⟨y,t,rfl⟩
      exact ⟨G y,(back t).1,rinj _ (site u).1 (site u).2 y hy sel e⟩
    · have ex : ∃ x ∈ xs, F x = y := by
        apply Classical.byContradiction
        intro missed
        exact t (.start y hy sel (fun x hx e => missed ⟨x,hx,e⟩))
      obtain ⟨x,hx,e⟩ := ex
      have keep : ¬ change x := by
        rintro ⟨w,q,rfl⟩
        subst y
        exact t (.next q hy sel)
      exact ⟨x,hx,(kept keep).trans e⟩

theorem ports_hall [Nonempty α] [Nonempty β]
    (hx : xs.Nodup) (hy : ys.Nodup)
    (left : Condition xs ys R 0)
    (right : Condition (select ys p) xs (fun y x => R x y) 0) :
    ∃ H : α → β, (∀ x ∈ xs, H x ∈ ys ∧ R x (H x)) ∧
      (∀ x ∈ xs, ∀ z ∈ xs, H x = H z → x = z) ∧
      (∀ y ∈ ys, p y → ∃ x ∈ xs, H x = y) := by
  obtain ⟨F,valid,inj⟩ := perfect hx hy left
  obtain ⟨G,rvalid,rinj⟩ := perfect (select_nodup hy p) hx right
  exact ports F G valid inj
    (fun y hy sel => rvalid y (mem_select.mpr ⟨hy,sel⟩))
    (fun y hy sel z hz sel' => rinj y (mem_select.mpr ⟨hy,sel⟩) z (mem_select.mpr ⟨hz,sel'⟩))

end GuardStrips.Hall
