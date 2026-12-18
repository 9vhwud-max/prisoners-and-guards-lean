import GuardStrips.FoldExampleSource

/-! # Dropping exactly one request is necessary and sufficient

The losses and credits below refer to Fold.Admissible and Fold.savings
on the actual square edit, before any packing. These are not Hall
counterexamples: all three original request sets match by active edges. -/
namespace GuardStrips.SquareHall.RigidCut.FoldExample
open Rings Hall Wing
set_option maxHeartbeats 1800000

variable {e : Example} {s : Point → Prop}

private theorem inj {A : List Point} (h : (A.map key).Nodup) :
    ∀ x ∈ A, ∀ y ∈ A, key x = key y → x=y := by
  induction A with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    intro x mx y my eq
    rcases List.mem_cons.mp mx with rfl|m <;> rcases List.mem_cons.mp my with rfl|u
    · rfl
    · exact False.elim (a (List.mem_map.mpr ⟨y,u,eq.symm⟩))
    · exact False.elim (a (List.mem_map.mpr ⟨x,m,eq⟩))
    · exact ih b x m y u eq

theorem Source.uniq (h : Source e) (s : Point → Prop) : Fold.Unique 120 (board e) s := by
  rintro x mx _ y my _ ⟨k,pos,a,b⟩
  rw [h.add] at mx my
  have eq := inj h.unique x mx y my (Fold.phase_iff.mpr (.inr (.inl ⟨k,pos,a,b⟩)))
  subst y
  omega

private theorem disjoint (h : Source e) {p q : Point} (a : p ∈ e.A) (d : q ∈ e.D)
    (eq : key p = key q) : False := by
  rw [← h.add] at a
  rw [← h.del] at d
  have ref (z : Point) (m : z ∈ changeSet 120 (board e) (reference 120)) :
      reference 120 z.1 z.2 = template z.1 z.2 := by
    have v := h.nw z m
    unfold NW at v
    exact nw_reference (by omega) (by omega)
  have t := (ref p (List.mem_append.mpr (.inl a))).trans
    ((Fold.template_phase eq).trans (ref q (List.mem_append.mpr (.inr d))).symm)
  have x := (extras_mem.mp a).2.2.2
  have y : reference 120 q.1 q.2 = 1 := (holes_mem.mp d).2.2.1
  exact Nat.zero_ne_one (x.symm.trans (t.trans y))

theorem Source.agree (h : Source e) (L : List Point) (sel : ∀ p ∈ e.A, s p ↔ p ∉ L) :
    Fold.pattern 120 (board e) s = lift (keep e L) e.D := by
  funext x y
  have off : Fold.erases 120 (board e) (x,y) ↔ key (x,y) ∈ e.D.map key := by
    rw [Fold.erases,h.del,List.mem_map]
    rfl
  have on : Fold.inserts 120 (board e) s (x,y) ↔ key (x,y) ∈ (keep e L).map key := by
    rw [Fold.inserts,h.add,List.mem_map]
    constructor
    · rintro ⟨p,m,t,r⟩
      exact ⟨p,List.mem_filter.mpr ⟨m,decide_eq_true ((sel p m).mp t)⟩,r⟩
    · rintro ⟨p,m,r⟩
      obtain ⟨a,d⟩ := List.mem_filter.mp m
      exact ⟨p,a,(sel p a).mpr (of_decide_eq_true d),r⟩
  unfold Fold.pattern lift
  split
  · rename_i er
    have no : key (x,y) ∉ (keep e L).map key := by
      intro t
      obtain ⟨p,m,eq⟩ := List.mem_map.mp t
      obtain ⟨q,d,r⟩ := List.mem_map.mp (off.mp er)
      exact disjoint h (List.mem_filter.mp m).1 d (eq.trans r.symm)
    simp only [no,off.mp er,ite_false,ite_true]
  · rename_i no
    simp only [on,mt off.mpr no,ite_false]

def repeated (D : List Point) (p : Point) :=
  D.any fun a => decide (key a = key p ∧ p.2 < a.2)

theorem Source.credit (h : Source e) :
    Fold.savings 120 (board e) = (e.D.filter (repeated e.D)).length := by
  unfold Fold.savings count select
  rw [h.del]
  apply congrArg List.length
  apply List.filter_congr
  intro p _
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Fold.credit,h.del,repeated,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨q,m,t,g,x,y⟩
    exact ⟨q,m,Fold.phase_iff.mpr (.inr (.inl ⟨t,g,x,y⟩)),by omega⟩
  · rintro ⟨q,m,eq,l⟩
    refine ⟨q,m,?_⟩
    rcases Fold.phase_iff.mp eq with rfl|b|⟨t,g,x,y⟩
    · omega
    · exact b
    · omega

def dropped (e : Example) (p : Point) := p ≠ e.drop

theorem Source.restore (h : Source e) :
    Fold.Admissible 120 (board e) (dropped e) ∧ Fold.loss 120 (board e) (dropped e) = 1 := by
  constructor
  · intro p m _ z see
    have nw := h.nw p (List.mem_append.mpr (.inl m))
    unfold NW at nw
    unfold Fold.sees at see
    rw [h.agree [e.drop] (fun _ _ => by simp [dropped])]
    exact h.repair _ _ (by omega) (by omega)
  · unfold Fold.loss
    rw [count_congr (q:=fun p => p=e.drop) (fun _ _ => by simp [dropped])]
    have m : e.drop ∈ plus 120 (board e) := h.add.symm ▸ h.member
    exact Nat.le_antisymm (singleton_le (extras_nodup _ _ _) _)
      (count_pos.mpr ⟨_,m,rfl⟩)

theorem Source.necessary (h : Source e) (nearby : ∃ p ∈ e.A, Fold.sees e.centre p)
    (ok : Fold.Admissible 120 (board e) s) : 1 ≤ Fold.loss 120 (board e) s := by
  apply Nat.le_of_not_gt
  intro no
  have all (p : Point) (m : p ∈ e.A) : s p := by
    apply Classical.byContradiction
    intro b
    have a : 0 < Fold.loss 120 (board e) s := count_pos.mpr ⟨p,h.add.symm ▸ m,b⟩
    omega
  obtain ⟨p,m,c⟩ := nearby
  have t := ok p (h.add.symm ▸ m) (all p m) e.centre c
  rw [h.agree [] (fun x u => iff_of_true (all x u) (by simp)),
    show keep e [] = e.A by simp [keep]] at t
  change test 8 (view (lift e.A e.D) e.centre.1 e.centre.2) at t
  unfold test at t
  have g : view (lift e.A e.D) e.centre.1 e.centre.2 1 1 = 1 := h.overload.2.2.1
  have r := h.overload.2.2.2
  omega

structure Result (e : Example) (a d m c : Nat) : Prop where
  original : Source e
  matchesAll : Matched e
  requests_count : (requests 120 (board e)).length = a
  active_count : count (minus 120 (board e))
    (near (requests 120 (board e)) (Active 120 (board e)) (fun _ => True)) = d
  mark_count : count (requests 120 (board e)) (Bridge.marked 120) = m
  credit : Fold.savings 120 (board e) = c
  unique : ∀ s, Fold.Unique 120 (board e) s
  mandatory : ∀ s, Fold.Admissible 120 (board e) s → 1 ≤ Fold.loss 120 (board e) s
  attainable : Fold.Admissible 120 (board e) (dropped e) ∧
    Fold.loss 120 (board e) (dropped e) = 1

private theorem outcome {a d m c : Nat} (t : Source e) (h : Matched e)
    (k : ∃ p ∈ e.A, Fold.sees e.centre p)
    (num : e.A.length = a ∧ e.D.length = d ∧ (e.A.filter readMark).length = m ∧
      (e.D.filter (repeated e.D)).length = c) : Result e a d m c :=
  ⟨t,h,by rw [t.req,num.1],t.neighbours.trans num.2.1,t.marks.trans num.2.2.1,
    t.credit.trans num.2.2.2,t.uniq,fun _ => t.necessary k,t.restore⟩

theorem small_tight : Result small 4 4 0 0 := by
  apply outcome (source certificates.1) matchings.1
  · exact ⟨(16,23),by decide,by unfold Fold.sees; decide⟩
  · native_decide

theorem marked_tight : Result marked 10 10 6 0 := by
  apply outcome (source certificates.2.1) matchings.2.1
  · exact ⟨(26,27),by decide,by unfold Fold.sees; decide⟩
  · native_decide

theorem paid_exact : Result paid 2 4 2 1 := by
  apply outcome (source certificates.2.2) matchings.2.2
  · exact ⟨(14,15),by decide,by unfold Fold.sees; decide⟩
  · native_decide

theorem no_repair {a m : Nat} (h : Result e a a m 0) :
    ¬ ∃ s, Fold.Unique 120 (board e) s ∧ Fold.Admissible 120 (board e) s ∧
      Fold.loss 120 (board e) s ≤ Fold.savings 120 (board e) := by
  rintro ⟨s,_,ok,b⟩
  have := h.mandatory s ok
  rw [h.credit] at b
  omega

end GuardStrips.SquareHall.RigidCut.FoldExample
