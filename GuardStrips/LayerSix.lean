import GuardStrips.LayerExamplePaths

/-! # Sharp threshold for failure of component splitting

A segment advancing at full speed in both directions would see the
alternating template word 01010. There is no such diagonal word at
stride two. Each block of four edges therefore loses at least one
unit of combined progress. A shortest walk never repeats a request. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings Hall RigidCut
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private def alt (u : Nat → Nat) : Bool :=
  decide (u 0 = 0 ∧ u 2 = 1 ∧ u 4 = 0 ∧ u 6 = 1 ∧ u 8 = 0)

private theorem finite : ∀ i : Fin 10, ∀ d : Fin 7,
    alt (fun t => template (i.val+t) (i.val+d.val+t)) = false ∧
    alt (fun t => template (i.val+d.val+t) (i.val+t)) = false := by decide +kernel

private theorem short (x d : Nat) :
    alt (fun t => template (x+t) (x+d+t)) = false ∧
    alt (fun t => template (x+d+t) (x+t)) = false := by
  let a := x%10
  let b := if d≤4 then d else 5+(d+1)%2
  have eq (t : Nat) :
      template (x+t) (x+d+t) = template (a+t) (a+b+t) ∧
      template (x+d+t) (x+t) = template (a+b+t) (a+t) := by
    rw [show x+t=a+t+10*(x/10) by unfold a;omega,
        show x+d+t=a+d+t+10*(x/10) by unfold a;omega,template_period,template_period]
    unfold b
    split
    · exact ⟨rfl,rfl⟩
    have u : ¬(a+d+t ≤ a+t+4) := by omega
    have v : ¬(a+(5+(d+1)%2)+t ≤ a+t+4) := by omega
    have e : Diagonal.stripe (a+t) (a+d+t) = Diagonal.stripe (a+t) (a+(5+(d+1)%2)+t) := by
      unfold Diagonal.stripe
      split
      · rfl
      split
      · rfl
      omega
    have h : a+t ≤ a+d+t := by omega
    have l : a+t ≤ a+(5+(d+1)%2)+t := by omega
    simp [template,Diagonal.corner,u,v,Nat.min_eq_left h,Nat.min_eq_left l,
      Nat.max_eq_right h,Nat.max_eq_right l,Nat.min_eq_right h,Nat.min_eq_right l,
      Nat.max_eq_left h,Nat.max_eq_left l,e]
  have h : (fun t => template (x+t) (x+d+t)) = (fun t => template (a+t) (a+b+t)) :=
    funext (fun t => (eq t).1)
  have l : (fun t => template (x+d+t) (x+t)) = (fun t => template (a+b+t) (a+t)) :=
    funext (fun t => (eq t).2)
  rw [h,l]
  exact finite ⟨a,by unfold a;omega⟩ ⟨b,by unfold b;split <;> omega⟩

theorem no_alternation (x y : Nat) :
    ¬ (template x y = 0 ∧ template (x+2) (y+2) = 1 ∧ template (x+4) (y+4) = 0 ∧
      template (x+6) (y+6) = 1 ∧ template (x+8) (y+8) = 0) := by
  have h : alt (fun t => template (x+t) (y+t)) = false := by
    rcases Nat.le_total x y with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact (short x d).1
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (short y d).2
  exact of_decide_eq_false h

variable {n k : Nat} {f : Field} {p q : Point}

private theorem disjoint (ma : p ∈ plus n f) (md : p ∈ minus n f) : False := by
  have := extras_mem.mp ma
  have := holes_mem.mp md
  omega

private theorem two_steps (a : Walk n f p q (k+2)) (mq : q ∈ plus n f) :
    ∃ u ∈ plus n f, ∃ v ∈ minus n f,
      Walk n f p u k ∧ Active n f u v ∧ Active n f q v := by
  cases a with
  | del _ _ d _ => exact False.elim (disjoint mq d)
  | add prev m _ e =>
    cases prev with
    | add _ _ g _ => exact False.elim (disjoint g m)
    | del h u v t => exact ⟨_,u,_,v,h,t,e⟩

private theorem loss (supp : ∀ r ∈ changeSet n f (reference n), NW n r)
    {a b c : Point} (mp : p ∈ plus n f) (ma : a ∈ minus n f)
    (mb : b ∈ plus n f) (mc : c ∈ minus n f) (mq : q ∈ plus n f)
    (u : Active n f p a) (v : Active n f b a) (w : Active n f b c) (z : Active n f q c) :
    q.1+q.2 ≤ p.1+p.2+15 := by
  have eq (r : Point) (m : r ∈ changeSet n f (reference n)) :
      reference n r.1 r.2 = template r.1 r.2 := by
    have := supp r m
    unfold NW at this
    exact nw_reference (by omega) (by omega)
  have plusbit (r : Point) (m : r ∈ plus n f) : template r.1 r.2 = 0 :=
    (eq r (List.mem_append.mpr (.inl m))).symm.trans (extras_mem.mp m).2.2.2
  have minusbit (r : Point) (m : r ∈ minus n f) : template r.1 r.2 = 1 :=
    (eq r (List.mem_append.mpr (.inr m))).symm.trans (holes_mem.mp m).2.2.1
  have g := active_close u
  have h := active_close v
  have i := active_close w
  have j := active_close z
  unfold close at g h i j
  apply Nat.le_of_not_gt
  intro bad
  apply no_alternation p.1 p.2
  refine ⟨plusbit p mp,?_,?_,?_,?_⟩
  · rw [show p.1+2 = a.1 by omega,show p.2+2 = a.2 by omega]
    exact minusbit a ma
  · rw [show p.1+4 = b.1 by omega,show p.2+4 = b.2 by omega]
    exact plusbit b mb
  · rw [show p.1+6 = c.1 by omega,show p.2+6 = c.2 by omega]
    exact minusbit c mc
  rw [show p.1+8 = q.1 by omega,show p.2+8 = q.2 by omega]
  exact plusbit q mq

/-- Total displacement, charged once per full four-edge block. -/
theorem Walk.pace (a : Walk n f p q k)
    (supp : ∀ r ∈ changeSet n f (reference n), NW n r) (mq : q ∈ plus n f) :
    q.1+q.2+k/4 ≤ p.1+p.2+4*k := by
  induction k using Nat.strongRecOn generalizing q with
  | ind k ih =>
    by_cases h : k<4
    · have := a.span
      omega
    obtain ⟨l,rfl⟩ : ∃ l, k=l+4 := ⟨k-4,by omega⟩
    obtain ⟨b,mb,c,mc,t,w,z⟩ := two_steps a mq
    obtain ⟨r,mr,u,mu,s,g,fst⟩ := two_steps t mb
    have := loss supp mr mu mb mc mq g fst w z
    have := ih l (by omega) s mr
    omega

theorem Walk.shortest (a : Walk n f p q k) :
    ∃ l, Walk n f p q l ∧ ∀ j, Walk n f p q j → l ≤ j := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ i, i < k ∧ Walk n f p q i
    · obtain ⟨i,lt,w⟩ := h
      exact ih i lt w
    exact ⟨k,a,fun j w => Nat.le_of_not_gt (fun lt => h ⟨j,lt,w⟩)⟩

private theorem request_list (a : Walk n f p q k) (mp : p ∈ plus n f) (mq : q ∈ plus n f)
    (least : ∀ j, Walk n f p q j → k ≤ j) :
    ∃ xs : List Point, xs.Nodup ∧ k+2=2*xs.length ∧
      ∀ r ∈ xs, r ∈ plus n f ∧ ∃ j ≤ k, Walk n f p r j := by
  induction k using Nat.strongRecOn generalizing q with
  | ind k ih =>
    by_cases h : k=0
    · subst k
      cases a
      refine ⟨[p],by simp,rfl,?_⟩
      intro r m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨mp,0,by decide,.here⟩
    have := (a.parity mp).1 mq
    obtain ⟨l,rfl⟩ : ∃ l, k=l+2 := ⟨k-2,by omega⟩
    obtain ⟨u,mu,v,mv,s,e,d⟩ := two_steps a mq
    have minimal (j : Nat) (w : Walk n f p u j) : l ≤ j := by
      have := least (j+2) (.add (.del w mu mv e) mv mq d)
      omega
    obtain ⟨xs,nd,len,hx⟩ := ih l (by omega) s mu minimal
    have fresh : q ∉ xs := by
      intro m
      obtain ⟨j,b,w⟩ := (hx _ m).2
      have := least j w
      omega
    refine ⟨q::xs,List.nodup_cons.mpr ⟨fresh,nd⟩,by rw [List.length_cons];omega,?_⟩
    intro r m
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨mq,l+2,by omega,a⟩
    obtain ⟨mr,j,lt,w⟩ := hx _ u
    exact ⟨mr,j,by omega,w⟩

theorem Walk.population (a : Walk n f p q k) (mp : p ∈ plus n f) (mq : q ∈ plus n f)
    (least : ∀ j, Walk n f p q j → k ≤ j) :
    k+2 ≤ 2*count (plus n f) (Linked n f p) := by
  obtain ⟨xs,nd,len,hx⟩ := request_list a mp mq least
  rw [len]
  apply Nat.mul_le_mul_left
  apply nd.length_le_of_subset
  intro r m
  obtain ⟨mr,j,_,w⟩ := hx _ m
  exact mem_select.mpr ⟨mr,j,w⟩

/-- The obstruction is internal to one active component; the endpoints
of a clash must be separated by at least six active incidences. -/
theorem obstruction_six (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (no : ¬ ∃ bs, Split (plus n f) (minus n f) bs) :
    ∃ p ∈ plus n f, ∃ q ∈ plus n f, ∃ t k : Nat, 0<t ∧
      close q (p.1+10*t,p.2+10*t) ∧ Walk n f p q k ∧
      (∀ j, Walk n f p q j → k ≤ j) ∧
      k%2=0 ∧ 6 ≤ k ∧ 20*t+k/4 ≤ 4*k+4 ∧ k+2 ≤ 2*count (plus n f) (Linked n f p) := by
  obtain ⟨p,mp,q,mq,t,_,ht,c,w,_⟩ := obstruction hn ok supp no
  obtain ⟨k,a,l⟩ := w.shortest
  have e := (a.parity mp).1 mq
  have h := a.pace supp mq
  refine ⟨p,mp,q,mq,t,k,ht,c,a,l,e,?_,?_,a.population mp mq l⟩
  all_goals simp only [close] at c;omega

theorem at_most_three (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (small : ∀ p ∈ plus n f, count (plus n f) (Linked n f p) ≤ 3) :
    ∃ bs, Split (plus n f) (minus n f) bs := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,mp,_,_,_,_,_,_,_,_,_,len,_,pop⟩ := obstruction_six hn ok supp no
  have := small p mp
  omega

theorem four_requests (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (no : ¬ ∃ bs, Split (plus n f) (minus n f) bs) :
    4 ≤ (plus n f).length := by
  apply Nat.le_of_not_gt
  intro h
  exact no (at_most_three hn ok supp (fun p _ => Nat.le_trans (count_le _ _) (by omega)))

end GuardStrips.SquareHall.Layer.Wall
