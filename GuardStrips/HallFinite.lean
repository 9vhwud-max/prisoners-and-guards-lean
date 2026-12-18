import GuardStrips.HallMatching

/-! # Hall's theorem with a prescribed defect

A nonempty proper tight set and its neighbours split off a subproblem
using the entire loss budget. Its complement must then match perfectly.
Without such a set, remove one left vertex. Spend a unit of defect if
possible; otherwise remove any one of its neighbours as well.
All subsets in the proof are predicates on the original types. -/

namespace GuardStrips.Hall
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {d : Nat}
open Classical

private theorem restrict (h : Condition xs ys R d) (p : α → Prop) :
    Condition (select xs p) (select ys (near xs R p)) R d := by
  intro q
  rw [count_select,count_select]
  refine Nat.le_trans (h (fun x => p x ∧ q x)) (Nat.add_le_add_right ?_ d)
  apply count_mono
  rintro y _ ⟨x,hx,⟨px,qx⟩,r⟩
  exact ⟨⟨x,hx,px,r⟩,x,mem_select.mpr ⟨hx,px⟩,qx,r⟩

private theorem complement (h : Condition xs ys R d) (p : α → Prop)
    (tight : count xs p = count ys (near xs R p)+d) :
    Condition (select xs (fun x => ¬p x)) (select ys (fun y => ¬ near xs R p y)) R 0 := by
  intro q
  let u (x : α) := p x ∨ q x
  let z := near xs R p
  have l : count xs u = count xs p + count (select xs (fun x => ¬p x)) q := by
    rw [← count_split xs p u]
    have a : count (select xs p) u = count xs p := by
      rw [count_select]
      exact count_congr (fun x _ => ⟨fun t => t.1,fun t => ⟨t,.inl t⟩⟩)
    have b : count (select xs (fun x => ¬p x)) u = count (select xs (fun x => ¬p x)) q := by
      apply count_congr
      intro x hx
      exact ⟨fun t => t.resolve_left (mem_select.mp hx).2,Or.inr⟩
    rw [a,b]
  have r : count ys (near xs R u) ≤ count ys z +
      count (select ys (fun y => ¬z y)) (near (select xs (fun x => ¬p x)) R q) := by
    rw [← count_split ys z (near xs R u)]
    apply Nat.add_le_add
    · exact count_le (select ys z) _
    · apply count_mono
      rintro y hy ⟨x,hx,hu,edge⟩
      have np : ¬p x := fun t => (mem_select.mp hy).2 ⟨x,hx,t,edge⟩
      exact ⟨x,mem_select.mpr ⟨hx,np⟩,hu.resolve_left np,edge⟩
  have main := h u
  unfold z at r
  omega

private def NoTight (xs : List α) (ys : List β) (R : α → β → Prop) (d : Nat) : Prop :=
  ¬ ∃ p : α → Prop, 0 < count xs p ∧ count xs p < xs.length ∧
    count xs p = count ys (near xs R p)+d

private theorem strict_tail {x : α} (fresh : x ∉ xs)
    (h : Condition (x::xs) ys R d) (strict : NoTight (x::xs) ys R d)
    (q : α → Prop) (pos : 0 < count xs q) :
    count xs q < count ys (near xs R q)+d := by
  let p (z : α) := z ≠ x ∧ q z
  have c : count (x::xs) p = count xs q := by
    rw [count_cons,ite_eq_right (by simp [p]),Nat.zero_add]
    exact count_congr fun z hz => ⟨fun t => t.2,fun t =>
      ⟨by intro e; subst z; contradiction,t⟩⟩
  have e : count ys (near (x::xs) R p) = count ys (near xs R q) := by
    apply count_congr
    intro y _
    constructor
    · rintro ⟨z,hz,⟨ne,qz⟩,r⟩
      exact ⟨z,(List.mem_cons.mp hz).resolve_left ne,qz,r⟩
    · rintro ⟨z,hz,qz,r⟩
      exact ⟨z,List.mem_cons_of_mem _ hz,⟨by intro eq; subst z; contradiction,qz⟩,r⟩
  have small : count (x::xs) p < (x::xs).length := by
    rw [c,List.length_cons]
    exact Nat.lt_succ_of_le (count_le _ _)
  have ne : count (x::xs) p ≠ count ys (near (x::xs) R p)+d :=
    fun eq => strict ⟨p,by omega,small,eq⟩
  have := h p
  omega

private theorem singleton_le (hy : ys.Nodup) (y : β) :
    (select ys (fun z => z=y)).length ≤ 1 := by
  have sub : select ys (fun z => z=y) ⊆ [y] := by
    intro z hz
    exact List.mem_singleton.mpr (mem_select.mp hz).2
  exact (select_nodup hy _).length_le_of_subset sub

private theorem find_neighbour {x : α} (h : Condition (x::xs) ys R 0) :
    ∃ y ∈ ys, R x y := by
  have p : 0 < count (x::xs) (fun z => z=x) := count_pos.mpr ⟨x,by simp,rfl⟩
  have a : 0 < count ys (near (x::xs) R (fun z => z=x)) :=
    Nat.lt_of_lt_of_le p (h _)
  obtain ⟨y,hy,z,_,rfl,e⟩ := count_pos.mp a
  exact ⟨y,hy,e⟩

private theorem solve (k : Nat) (xs : List α) (ys : List β) (R : α → β → Prop) (d : Nat)
    (size : xs.length ≤ k) (hx : xs.Nodup) (hy : ys.Nodup) (h : Condition xs ys R d) :
    Nonempty (Matching xs ys R d) := by
  induction k generalizing xs ys d with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨fun _ => none,by simp,by simp,by simp⟩
  | succ k ih =>
    by_cases strict : NoTight xs ys R d
    · cases xs with
      | nil => exact ⟨fun _ => none,by simp,by simp,by simp⟩
      | cons x xs =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hx
        have less : xs.length ≤ k := Nat.le_of_succ_le_succ size
        cases d with
        | succ d =>
          have sub : Condition xs ys R d := by
            intro q
            by_cases pos : 0 < count xs q
            · have := strict_tail fresh h strict q pos
              omega
            · omega
          obtain ⟨m⟩ := ih xs ys d less tail hy sub
          exact ⟨prepend fresh (fun _ t => t) m none (by simp) (by simp; omega)⟩
        | zero =>
          obtain ⟨y,inY,edge⟩ := find_neighbour h
          let p (z : β) := z=y
          let zs := select ys (fun z => ¬p z)
          have sub : Condition xs zs R 0 := by
            intro q
            by_cases pos : 0 < count xs q
            · have := strict_tail fresh h strict q pos
              have := count_split ys p (near xs R q)
              have up := Nat.le_trans (count_le (select ys p) (near xs R q)) (singleton_le hy y)
              unfold zs
              omega
            · omega
          obtain ⟨m⟩ := ih xs zs 0 less tail (select_nodup hy _) sub
          have chosen : ∀ z, some y = some z → z ∈ ys ∧ R x z ∧ z ∉ zs := by
            intro z hz
            have := Option.some.inj hz
            subst z
            exact ⟨inY,edge,fun t => (mem_select.mp t).2 rfl⟩
          exact ⟨prepend fresh (fun _ t => (mem_select.mp t).1) m (some y) chosen (by simp)⟩
    · unfold NoTight at strict
      obtain ⟨p,pos,lt,tight⟩ := Classical.byContradiction strict
      have small₁ : (select xs p).length ≤ k := by
        change count xs p ≤ k
        omega
      have small₂ : (select xs (fun x => ¬ p x)).length ≤ k := by
        change count xs (fun x => ¬p x) ≤ k
        have := count_complement xs p
        omega
      obtain ⟨a⟩ := ih _ _ d small₁ (select_nodup hx _) (select_nodup hy _) (restrict h p)
      obtain ⟨b⟩ := ih _ _ 0 small₂ (select_nodup hx _) (select_nodup hy _) (complement h p tight)
      exact ⟨merge a b⟩

/-- Defect form of Hall's marriage theorem, including both empty shores. -/
theorem hall (hx : xs.Nodup) (hy : ys.Nodup) (h : Condition xs ys R d) :
    Nonempty (Matching xs ys R d) :=
  solve xs.length xs ys R d (Nat.le_refl _) hx hy h

theorem hall_iff (hx : xs.Nodup) (hy : ys.Nodup) :
    Condition xs ys R d ↔ Nonempty (Matching xs ys R d) :=
  ⟨hall hx hy, fun ⟨m⟩ => m.condition hx⟩

theorem perfect [Nonempty β] (hx : xs.Nodup) (hy : ys.Nodup)
    (h : Condition xs ys R 0) :
    ∃ F : α → β, (∀ x ∈ xs, F x ∈ ys ∧ R x (F x)) ∧
      (∀ x ∈ xs, ∀ z ∈ xs, F x = F z → x = z) := by
  obtain ⟨m⟩ := hall hx hy h
  exact m.full

end GuardStrips.Hall
