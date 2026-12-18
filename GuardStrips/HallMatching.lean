import GuardStrips.HallModel

/-! # Counting injections and composing disjoint partial matchings -/
namespace GuardStrips.Hall

universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {d e : Nat}
open Classical

private theorem image_count (l : List α) (g : α → Option β) :
    (l.filterMap g).length + count l (fun x => g x = none) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons,count_cons]
    cases h : g x <;> simp <;> omega

private theorem image_simple (l : List α) (g : α → Option β) (nd : l.Nodup)
    (one : ∀ x ∈ l, ∀ z ∈ l, ∀ y, g x = some y → g z = some y → x = z) :
    (l.filterMap g).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have simple := ih tail (fun i hi j hj => one i (by simp [hi]) j (by simp [hj]))
    rw [List.filterMap_cons]
    cases h : g x with
    | none => exact simple
    | some y =>
      refine List.nodup_cons.mpr ⟨?_,simple⟩
      intro hit
      obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp hit
      have z := one x (by simp) j (by simp [hj]) y h eq
      exact fresh (z ▸ hj)

theorem Matching.condition (m : Matching xs ys R d) (hx : xs.Nodup) :
    Condition xs ys R d := by
  intro p
  have one := image_simple _ m.pick (select_nodup hx p)
    (fun x h z k => m.inj x (mem_select.mp h).1 z (mem_select.mp k).1)
  have sub : (select xs p).filterMap m.pick ⊆ select ys (near xs R p) := by
    intro y hy
    obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hy
    obtain ⟨inX,px⟩ := mem_select.mp hx
    obtain ⟨inY,edge⟩ := m.valid x inX y e
    exact mem_select.mpr ⟨inY,x,inX,px,edge⟩
  have a := one.length_le_of_subset sub
  have b := image_count (select xs p) m.pick
  have c := count_split xs p (fun x => m.pick x = none)
  have := m.loss
  change (select xs p).length ≤ (select ys (near xs R p)).length + d
  omega

theorem Matching.length_le (m : Matching xs ys R d) (hx : xs.Nodup) :
    xs.length ≤ ys.length+d := by
  have a := m.condition hx (fun _ => True)
  rw [count_true] at a
  exact Nat.le_trans a (Nat.add_le_add_right (count_le _ _) _)

theorem Matching.full [Nonempty β] (m : Matching xs ys R 0) :
    ∃ F : α → β, (∀ x ∈ xs, F x ∈ ys ∧ R x (F x)) ∧
      (∀ x ∈ xs, ∀ z ∈ xs, F x = F z → x = z) := by
  let F := fun x => (m.pick x).getD (Classical.choice ‹Nonempty β›)
  have eq (x : α) (h : x ∈ xs) : m.pick x = some (F x) := by
    cases e : m.pick x with
    | none =>
      have a : 0 < count xs (fun i => m.pick i = none) :=
        count_pos.mpr ⟨x,h,e⟩
      have := m.loss
      omega
    | some y => simp [F,e]
  refine ⟨F,fun x hx => m.valid x hx _ (eq x hx),?_⟩
  intro x hx z hz h
  exact m.inj x hx z hz (F x) (eq x hx) (by rw [eq z hz,h])

/-- Merge the two matchings found on a tight subproblem and its complement. -/
noncomputable def merge {p : α → Prop} {q : β → Prop}
    (a : Matching (select xs p) (select ys q) R d)
    (b : Matching (select xs (fun x => ¬ p x)) (select ys (fun y => ¬ q y)) R e) :
    Matching xs ys R (d+e) := by
  let g (x : α) := if p x then a.pick x else b.pick x
  have valid (x : α) (hx : x ∈ xs) (y : β) (h : g x = some y) :
      (y ∈ ys ∧ R x y) ∧ (p x ↔ q y) := by
    unfold g at h
    split at h
    · rename_i t
      obtain ⟨hy,r⟩ := a.valid x (mem_select.mpr ⟨hx,t⟩) y h
      exact ⟨⟨(mem_select.mp hy).1,r⟩,iff_of_true t (mem_select.mp hy).2⟩
    · rename_i t
      obtain ⟨hy,r⟩ := b.valid x (mem_select.mpr ⟨hx,t⟩) y h
      exact ⟨⟨(mem_select.mp hy).1,r⟩,iff_of_false t (mem_select.mp hy).2⟩
  refine ⟨g,fun x hx y h => (valid x hx y h).1,?_,?_⟩
  · intro x hx z hz y u v
    have t := (valid x hx y u).2.trans (valid z hz y v).2.symm
    by_cases ax : p x
    · have az := t.mp ax
      apply a.inj x (mem_select.mpr ⟨hx,ax⟩) z (mem_select.mpr ⟨hz,az⟩) y
      · simpa [g,ax] using u
      · simpa [g,az] using v
    · have az := mt t.mpr ax
      apply b.inj x (mem_select.mpr ⟨hx,ax⟩) z (mem_select.mpr ⟨hz,az⟩) y
      · simpa [g,ax] using u
      · simpa [g,az] using v
  · rw [← count_split xs p]
    apply Nat.add_le_add
    · refine Nat.le_trans (count_mono ?_) a.loss
      intro x hx
      simp [g,(mem_select.mp hx).2]
    · refine Nat.le_trans (count_mono ?_) b.loss
      intro x hx
      simp [g,(mem_select.mp hx).2]

/-- Add a fresh row with either a new occupied target or one unit of loss. -/
noncomputable def prepend {x : α} {zs : List β} (fresh : x ∉ xs)
    (sub : zs ⊆ ys) (m : Matching xs zs R d) (o : Option β)
    (valid : ∀ y, o = some y → y ∈ ys ∧ R x y ∧ y ∉ zs)
    (cost : (if o = none then 1 else 0) + d ≤ e) : Matching (x::xs) ys R e := by
  let g (z : α) := if z=x then o else m.pick z
  have old (i : α) (hi : i ∈ xs) : g i = m.pick i :=
    ite_eq_right (by intro eq; subst i; exact fresh hi)
  have head : g x = o := ite_eq_left rfl
  have used (i : α) (hi : i ∈ xs) (y : β) (h : g i = some y) :
      y ∈ zs ∧ R i y := m.valid i hi y ((old i hi).symm.trans h)
  refine ⟨g,?_,?_,?_⟩
  · intro i hi y h
    rcases List.mem_cons.mp hi with rfl | t
    · obtain ⟨a,b,_⟩ := valid y (head.symm.trans h)
      exact ⟨a,b⟩
    · obtain ⟨a,b⟩ := used _ t y h
      exact ⟨sub a,b⟩
  · intro i hi j hj y gi gj
    rcases List.mem_cons.mp hi with rfl | ti
    · rcases List.mem_cons.mp hj with rfl | tj
      · rfl
      · exact False.elim ((valid y (head.symm.trans gi)).2.2 (used _ tj y gj).1)
    · rcases List.mem_cons.mp hj with rfl | tj
      · exact False.elim ((valid y (head.symm.trans gj)).2.2 (used _ ti y gi).1)
      · exact m.inj i ti j tj y ((old i ti).symm.trans gi) ((old j tj).symm.trans gj)
  · rw [count_cons]
    have eq : count xs (fun i => g i = none) = count xs (fun i => m.pick i = none) :=
      count_congr fun i hi => by rw [old _ hi]
    simp only [eq,head]
    exact Nat.le_trans (Nat.add_le_add_left m.loss _) cost

end GuardStrips.Hall
