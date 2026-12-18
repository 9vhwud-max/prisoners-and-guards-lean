import GuardStrips.CircuitCostFill

/-! # The uniform rank at the first winning deletion budget

Fix a canonical edit with h holes. A different NW edit g may have
the same h holes in number but more requests. Any legal reversal
restoring a nonempty set of holes now has to eliminate *all* its gain,
because a positive edit with fewer than h holes is impossible.
This forces a uniform transversal rank and strong reverse expansion
for the active relation of g, before thinning it to a circuit. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings
set_option maxHeartbeats 1500000

variable {n : Nat} {f g : Field} {p q : Point} {D J : Point → Prop}

private theorem undo_edit (e : Edit n g) (ok : legal n (undo n g D J)) :
    Edit n (undo n g D J) := by
  refine ⟨ok,?_⟩
  intro z m
  apply e.support
  exact List.mem_append.mpr ((List.mem_append.mp m).imp
    (fun h => (undo_plus.mp h).1) (fun h => (undo_minus.mp h).1))

private theorem undo_sizes (n : Nat) (g : Field) (D J : Point → Prop) :
    (plus n (undo n g D J)).length + count (plus n g) D = (plus n g).length ∧
    (minus n (undo n g D J)).length + count (minus n g) J = (minus n g).length := by
  have a : (plus n (undo n g D J)).length = count (plus n g) (fun z => ¬D z) := by
    apply lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
    intro z
    rw [undo_plus,mem_select]
  have b : (minus n (undo n g D J)).length = count (minus n g) (fun z => ¬J z) := by
    apply lengths (holes_nodup _ _ _) (select_nodup (holes_nodup _ _ _) _)
    intro z
    rw [undo_minus,mem_select]
  exact ⟨by rw [a,Nat.add_comm,count_complement],by rw [b,Nat.add_comm,count_complement]⟩

private theorem gain_eq (hn : 20 ≤ n) (e : Edit n g) :
    total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
  balance e.ok (BandRepair.repaired_legal n hn)

noncomputable def retain (n : Nat) (g : Field) (P : Point → Prop) :=
  undo n g (fun z => ¬P z) (fun _ => False)

theorem retain_plus {P : Point → Prop} :
    p ∈ plus n (retain n g P) ↔ p ∈ plus n g ∧ P p := by
  rw [retain,undo_plus,Classical.not_not]

theorem retain_minus {P : Point → Prop} :
    p ∈ minus n (retain n g P) ↔ p ∈ minus n g := by
  rw [retain,undo_minus]
  simp

theorem retain_edit (hn : 20 ≤ n) (e : Edit n g) (P : Point → Prop) :
    Edit n (retain n g P) :=
  undo_edit e (safe_undo hn e.ok (fun _ _ _ _ _ a => False.elim a))

private theorem retain_sizes (n : Nat) (g : Field) (P : Point → Prop) :
    (plus n (retain n g P)).length = count (plus n g) P ∧
    (minus n (retain n g P)).length = (minus n g).length := by
  refine ⟨?_,lengths (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => retain_minus)⟩
  apply lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
  intro z
  rw [retain_plus,mem_select]

variable (c : Canonical n f) (e : Edit n g) (budget : (minus n g).length = (minus n f).length)
include c e budget

/-- Every h+1 request set is canonical with the same deletions. -/
theorem super_canonical (P : Point → Prop) (h : count (plus n g) P = (minus n g).length + 1) :
    Canonical n (retain n g P) := by
  have t := retain_edit c.large e P
  obtain ⟨a,b⟩ := retain_sizes n g P
  have := gain_eq c.large t
  have := size c
  exact transfer c ⟨t.ok,t.support,by omega⟩ (by omega)

/-- Every h-set is a tie and its minimum cost over *all* legal NW
completions, not just its active neighbourhood, is exactly h. -/
theorem super_minimum (P : Point → Prop) (h : count (plus n g) P = (minus n g).length) :
    Tie n (retain n g P) ∧ Minimum n (fun z => z ∈ plus n g ∧ P z) (minus n g).length := by
  have t := retain_edit c.large e P
  obtain ⟨a,b⟩ := retain_sizes n g P
  refine ⟨⟨t,by omega⟩,⟨retain n g P,t,fun _ => retain_plus,b⟩,?_⟩
  intro w u eq
  have l := lengths (extras_nodup n w (reference n))
    (extras_nodup n (retain n g P) (reference n)) (fun z => (eq z).trans retain_plus.symm)
  change (plus n w).length = (plus n (retain n g P)).length at l
  have := size c
  have := substitution c u (by omega)
  omega

theorem super_exchange (ok : legal n (undo n g D J)) (pos : 0 < count (minus n g) J) :
    total n g + count (minus n g) J ≤ total n (reference n) + count (plus n g) D := by
  have h := undo_edit e ok
  obtain ⟨a,b⟩ := undo_sizes n g D J
  have u : total n (undo n g D J) ≤ total n (reference n) := by
    apply Nat.le_of_not_gt
    intro win
    have := (lower c (g:=undo n g D J) ⟨ok,h.support,win⟩).2
    omega
  have := gain_eq c.large h
  have := gain_eq c.large e
  omega

theorem super_reverse (J : Point → Prop) (pos : 0 < count (minus n g) J) :
    total n g + count (minus n g) J ≤ total n (reference n) +
      count (plus n g) (near (minus n g) (fun y x => Active n g x y) J) := by
  apply super_exchange c e budget _ pos
  apply safe_undo c.large e.ok
  exact fun _ _ y m out v edge => out ⟨y,m,v,edge⟩

theorem super_degree (m : q ∈ minus n g) :
    total n g + 1 ≤ total n (reference n) + count (plus n g) (fun x => Active n g x q) := by
  have u : 0 < count (minus n g) (fun y => y=q) := count_pos.mpr ⟨q,m,rfl⟩
  have a := super_reverse c e budget _ u
  have h : count (plus n g) (near (minus n g) (fun y x => Active n g x y) (fun y => y=q)) ≤
      count (plus n g) (fun x => Active n g x q) := by
    apply count_mono
    rintro x _ ⟨_,_,rfl,z⟩
    exact z
  omega

theorem super_cut (P : Point → Prop) :
    min (minus n g).length (count (plus n g) P) ≤
      count (minus n g) (near (plus n g) (Active n g) P) := by
  let N := near (plus n g) (Active n g) P
  have a := count_complement (minus n g) N
  by_cases pos : 0 < count (minus n g) (fun y => ¬N y)
  · have t := super_exchange c e budget (D:=fun x => ¬P x)
      (safe_undo c.large e.ok (fun x m y _ v out h => out ⟨x,m,Classical.not_not.mp v,h⟩)) pos
    have := gain_eq c.large e
    have := count_complement (plus n g) P
    change _ ≤ count (minus n g) N
    omega
  change _ ≤ count (minus n g) N
  omega

/-- Every set of at most h requests has an active matching on g. -/
theorem super_matching (P : Point → Prop) (small : count (plus n g) P ≤ (minus n g).length) :
    Nonempty (Matching (select (plus n g) P) (minus n g) (Active n g) 0) := by
  apply hall (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _)
  intro B
  rw [count_select,Nat.add_zero]
  have le := Nat.le_trans (count_mono (p:=fun x => P x ∧ B x) (fun _ _ a => a.1)) small
  have h := super_cut c e budget (fun x => P x ∧ B x)
  rw [Nat.min_eq_right le] at h
  refine Nat.le_trans h (count_mono ?_)
  rintro y _ ⟨x,m,⟨a,b⟩,edge⟩
  exact ⟨x,mem_select.mpr ⟨m,a⟩,b,edge⟩

/-- Isolate the geometric input: restoring one hole costs at most three requests. -/
theorem super_gain (earliest : ∃ y ∈ minus n g, ∃ B : Point → Prop,
    count (plus n g) B ≤ 3 ∧ legal n (undo n g B (fun z => z=y))) :
    total n g ≤ total n (reference n) + 2 := by
  obtain ⟨y,m,B,small,ok⟩ := earliest
  have one : 0 < count (minus n g) (fun z => z=y) := count_pos.mpr ⟨y,m,rfl⟩
  have := super_exchange c e budget ok one
  omega

/-- At gain two, every such repair pays the full price and produces
a strictly smaller tie. This remains true for non-active repairs. -/
theorem super_tie (gain : total n g = total n (reference n) + 2) (m : q ∈ minus n g)
    (ok : legal n (undo n g D (fun z => z=q))) (small : count (plus n g) D ≤ 3) :
    count (plus n g) D = 3 ∧ Tie n (undo n g D (fun z => z=q)) ∧
      (minus n (undo n g D (fun z => z=q))).length + 1 = (minus n f).length := by
  have pos : 0 < count (minus n g) (fun z => z=q) := count_pos.mpr ⟨q,m,rfl⟩
  have h := super_exchange c e budget ok pos
  have t := undo_edit e ok
  obtain ⟨a,b⟩ := undo_sizes n g D (fun z => z=q)
  have := gain_eq c.large e
  exact ⟨by omega,⟨t,by omega⟩,by omega⟩

theorem super_one (cheap : ∃ y ∈ minus n g, ∃ B : Point → Prop,
    count (plus n g) B ≤ 2 ∧ legal n (undo n g B (fun z => z=y))) :
    total n g ≤ total n (reference n) + 1 ∧
    (total n g = total n (reference n) + 1 ↔ Canonical n g) := by
  obtain ⟨y,m,B,small,ok⟩ := cheap
  have one : 0 < count (minus n g) (fun z => z=y) := count_pos.mpr ⟨y,m,rfl⟩
  have := super_exchange c e budget ok one
  refine ⟨by omega,?_,fun h => h.one⟩
  intro gain
  have := gain_eq c.large e
  have := size c
  exact transfer c ⟨e.ok,e.support,by omega⟩ (by omega)

omit e budget in
theorem pair_tie (m : q ∈ minus n f)
    (ok : legal n (undo n f D (fun z => z=q))) (small : count (plus n f) D ≤ 2) :
    count (plus n f) D = 2 ∧ Tie n (undo n f D (fun z => z=q)) ∧
      (minus n (undo n f D (fun z => z=q))).length + 1 = (minus n f).length := by
  have pos : 0 < count (minus n f) (fun z => z=q) := count_pos.mpr ⟨q,m,rfl⟩
  have a : Edit n f := ⟨c.ok,c.support⟩
  have h := super_exchange c a rfl ok pos
  have t := undo_edit a ok
  obtain ⟨u,v⟩ := undo_sizes n f D (fun z => z=q)
  have := c.one
  have := size c
  exact ⟨by omega,⟨t,by omega⟩,by omega⟩

omit e budget in
/-- Every possible replacement for either dropped request sees the
very same restored hole through a concrete obstruction. In particular
the original requests are both blocked, even individually. -/
theorem pair_barrier {a : Point} (m : q ∈ minus n f)
    (ok : legal n (undo n f D (fun z => z=q))) (small : count (plus n f) D ≤ 2)
    (ma : a ∈ plus n f) (da : D a) (h : Free n (drop n f a) p) :
    let u := undo n f D (fun z => z=q)
    ¬ Free n u p ∧ close p q ∧ ∃ z, sees z p ∧ sees z q ∧
      full n (fill u p) z ∧ (z=p ∨ Frost.Tight n u z) := by
  let u := undo n f D (fun z => z=q)
  obtain ⟨_,t,k⟩ := pair_tie c m ok small
  have raised (x : Point) (ne : x ≠ q) : u x.1 x.2 ≤ drop n f a x.1 x.2 := by
    simp only [u,drop,undo,Prod.eta,ne,and_false,ite_false]
    split
    · exact Nat.zero_le _
    rename_i no
    rw [ite_eq_right (show ¬ (x ∈ plus n f ∧ x = a) from
      fun b => no (b.2.symm ▸ (show a ∈ plus n f ∧ D a from ⟨ma,da⟩)))]
    exact Nat.le_refl _
  have ne : p ≠ q := by
    intro eq
    subst q
    have := (holes_mem.mp m).2.2.1
    have := h.old
    omega
  have empty : u p.1 p.2 = 0 := Nat.eq_zero_of_le_zero (h.empty ▸ raised p ne)
  have no : ¬ Free n u p := blocked c t (Nat.lt_of_succ_le (Nat.le_of_eq k))
  obtain ⟨y,v,s,w⟩ := collision h t.toEdit empty no
  have eq : y=q := by
    apply Classical.byContradiction
    intro out
    have l := raised y out
    have on : u y.1 y.2 = 1 := (extras_mem.mp v).2.2.1
    have off := (extras_mem.mp v).2.2.2
    omega
  subst y
  exact ⟨no,s,w⟩

omit e budget in
theorem pair_blocked (m : q ∈ minus n f)
    (ok : legal n (undo n f D (fun z => z=q))) (small : count (plus n f) D ≤ 2)
    (mp : p ∈ plus n f) (dp : D p) :
    let u := undo n f D (fun z => z=q)
    ¬ Free n u p ∧ close p q ∧ ∃ z, sees z p ∧ sees z q ∧
      full n (fill u p) z ∧ (z=p ∨ Frost.Tight n u z) :=
  pair_barrier c m ok small mp dp (drop_free c mp)

end GuardStrips.SquareHall.RigidCut.Cost
