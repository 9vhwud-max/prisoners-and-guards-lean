import GuardStrips.BankColors

/-! A cut with no core requests needs two ordinary bridges that are in
the same right-bank component. More generally the shortfall cannot
exceed core size plus the number of ordinary bridges minus one for
every represented edge component. -/
namespace GuardStrips.SquareHall.Bank
open Rings Hall Wing Bridge
variable {n : Nat} {f : Field} {Q : Point → Prop} {c : Point → Nat} {qs : List Point}

theorem banks_multi (hn : 20≤n) (ok : legal n f) (color : Coloring n f Q c)
    (choice : Reps n f Q c qs) :
    count (requests n f) (fun p => banks n p ∧ Q p) ≤
    count (minus n f) (fun z => bankH n f Q z ∧ z∉qs) := by
  let L := fun p => delta n p ≤ -3 ∧ Q p
  have left : count (requests n f) L ≤
      count (minus n f) (fun z => delta n z<5 ∧ bankH n f Q z ∧ z∉qs) := by
    have a := joint_condition (n:=n) (f:=f) hn ok L (by
      rintro p _ ⟨t,_⟩; exact .inl (.inl t)) (fun _ => True)
    rw [Nat.add_zero,count_true] at a
    refine Nat.le_trans a (count_mono ?_)
    rintro z _ ⟨p,h,_,d⟩
    obtain ⟨m,l,u⟩ := mem_select.mp h
    have := delta_step (n:=n) d
    exact ⟨by omega,⟨p,m,⟨.inl l,u⟩,d⟩,fun e => by have := (choice.valid _ e).2.1.1;omega⟩
  have right : count (requests n f) (east n Q) ≤
      count (minus n f) (fun z => ¬delta n z<5 ∧ bankH n f Q z ∧ z∉qs) := by
    refine Nat.le_trans (multi_cut hn ok color choice (east n Q) (fun _ _ e => e)) (count_mono ?_)
    rintro z _ ⟨⟨p,m,⟨t,s⟩,d⟩,e⟩
    have := delta_step (n:=n) d
    exact ⟨by omega,⟨p,m,⟨.inr t,s⟩,d⟩,e⟩
  rw [← count_split (requests n f) (fun p => delta n p ≤ -3),
    ← count_split (minus n f) (fun z => delta n z<5)]
  rw [count_select (requests n f),count_select (requests n f),count_select (minus n f),count_select (minus n f)]
  apply Nat.add_le_add
  · refine Nat.le_trans (count_mono ?_) left
    exact fun _ _ e => ⟨e.1,e.2.2⟩
  · refine Nat.le_trans (count_mono ?_) right
    exact fun _ _ e => ⟨e.2.1.resolve_left e.1,e.2.2⟩

theorem component_bound (hn : 20≤n) (ok : legal n f) (fee : Fee n f) (color : Coloring n f Q c)
    (choice : Reps n f Q c qs) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        (count (minus n f) (ordinary n f Q) - qs.length) := by
  have x := combine fee (fun z => z∉qs) (banks_multi hn ok color choice)
  have y := count_split (minus n f) (fun z => z∈qs) (ordinary n f Q)
  rw [count_select,count_select] at y
  have z : qs.length ≤ count (minus n f) (fun z => z∈qs ∧ ordinary n f Q z) := by
    apply choice.nd.length_le_of_subset
    intro p m
    exact mem_select.mpr ⟨(choice.valid p m).1,m,(choice.valid p m).2⟩
  have w : count (minus n f) (fun z => ordinary n f Q z ∧ z∉qs) ≤
      count (minus n f) (fun z => ¬z∈qs ∧ ordinary n f Q z) :=
    count_mono (fun _ _ a => ⟨a.2,a.1⟩)
  omega

theorem collision (hn : 20≤n) (ok : legal n f) (fee : Fee n f) (color : Coloring n f Q c)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬core n p) :
    ∃ q ∈ minus n f, ∃ z ∈ minus n f,
      ordinary n f Q q ∧ ordinary n f Q z ∧ c q=c z ∧ q≠z := by
  apply Classical.byContradiction
  intro h
  have reps : Reps n f Q c (select (minus n f) (ordinary n f Q)) := by
    refine ⟨fun _ m => mem_select.mp m,?_,select_nodup (holes_nodup _ _ _) _⟩
    intro q m z u eq
    obtain ⟨a,b⟩ := mem_select.mp m
    obtain ⟨d,e⟩ := mem_select.mp u
    exact Classical.byContradiction fun g => h ⟨q,a,z,d,b,e,eq,g⟩
  have x := component_bound hn ok fee color reps
  rw [show (select (minus n f) (ordinary n f Q)).length = count (minus n f) (ordinary n f Q)
    from rfl] at x
  have z : count (requests n f) (fun p => core n p ∧ Q p) = 0 := Nat.eq_zero_of_not_pos
    (fun a => by obtain ⟨p,m,t,s⟩ := count_pos.mp a; exact empty p m s t)
  omega

theorem separated (hn : 20≤n) (ok : legal n f) (fee : Fee n f)
    (color : Coloring n f (fun _ => True) c)
    (empty : ∀ p ∈ requests n f, ¬core n p)
    (sep : ∀ q ∈ minus n f, ∀ z ∈ minus n f,
      ordinary n f (fun _ => True) q → ordinary n f (fun _ => True) z → c q=c z → q=z) :
    Condition (requests n f) (minus n f) close 0 := by
  intro Q
  rw [Nat.add_zero]
  apply Nat.le_of_not_gt
  intro bad
  have C : Coloring n f Q c := fun p m t => color p m ⟨t.1,trivial⟩
  have full {q} (h : ordinary n f Q q) : ordinary n f (fun _ => True) q := by
    obtain ⟨⟨l,r,⟨p,m,⟨b,_⟩,d⟩,s,h,⟨e,_⟩,t⟩,a⟩ := h
    exact ⟨⟨l,r,⟨p,m,⟨b,trivial⟩,d⟩,s,h,⟨e,trivial⟩,t⟩,a⟩
  obtain ⟨q,m,z,d,a,b,eq,ne⟩ := collision hn ok fee C bad (fun p h _ => empty p h)
  exact ne (sep q m z d (full a) (full b) eq)

end GuardStrips.SquareHall.Bank
