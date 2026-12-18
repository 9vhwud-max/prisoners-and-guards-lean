import GuardStrips.CircuitTwinPath
import GuardStrips.CircuitTwinTable
import GuardStrips.CircuitTwinRestore
import GuardStrips.CircuitTwinCover

/-! # A restoration of cost at most two in the first two-site neighbourhood

The first hole itself can require three. We need only look within
Chebyshev distance two of an appropriate end of the first occupied
deletion diagonal. The search uses actual local occupancy, not merely
the conflict graph. There is no minimality or size hypothesis on the edit.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000


variable {n : Nat} {g a b : Field} {p q : Point}

private def Can (n : Nat) (g : Field) (q : Point) : Prop :=
  ∃ p ∈ minus n g, close q p ∧ ∃ D : Point → Prop, count (plus n g) D ≤ 2 ∧
    legal n (undo n g D (fun y => y=p))

private theorem retain (lo : Fits a b) (hi : Fits b (actual n g q))
    (eq : a p.1 p.2 = actual n g q p.1 p.2) :
    b p.1 p.2 = actual n g q p.1 p.2 :=
  Nat.le_antisymm (hi _ _) (Nat.le_trans (Nat.le_of_eq eq.symm) (lo _ _))

private theorem paid (hn : 20 ≤ n) (e : Edit n g) (m : q ∈ minus n g)
    (pbox : p ∈ Probe.box o 2) (h : pos q p ∈ minus n g)
    (eq : Knows b (actual n g q) (Probe.box p 2)) (x : pay (sample q) b p = true) :
    Can n g q := by
  unfold pay at x
  obtain ⟨D,sub,d,u⟩ := certificate x
  have c := inside pbox
  refine ⟨_,h,?_,restore hn e m c h d ?_ ?_⟩
  · simp only [close,pos]
    omega
  · intro r mr
    obtain ⟨mem,z⟩ := List.mem_filter.mp (sub mr)
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    exact ⟨z.1,range_near pbox r mem⟩
  apply pass_mono u
  intro r cr
  have t := eq r ((Probe.box_iff (by omega)).mpr cr)
  simp only [undoLocal,t,Nat.le_refl]

private theorem solved (hn : 20 ≤ n) (e : Edit n g) (m : q ∈ minus n g)
    (eq : Knows a (actual n g q) (Probe.box o 2)) (lo : Fits a (actual n g q))
    (h : solve (sample q) a = true) : Can n g q := by
  rw [solve,Bool.or_eq_true] at h
  rcases h with h|h
  · exact paid hn e m core (by rw [centre];exact m) eq h
  obtain ⟨p,mp,w⟩ := List.any_eq_true.mp h
  simp only [more,Bool.and_eq_true,beq_iff_eq] at w
  have hole : pos q p ∈ minus n g := by
    apply Classical.byContradiction
    intro no
    have d := eq p mp
    simp only [actual,Prod.eta,no,ite_false,w.1.1,w.1.2] at d
    split at d <;> omega
  obtain ⟨b,l,v,s,x⟩ := completion hn e m (fun w => pay (sample q) w p)
    (xs := (Probe.box p 2).filter fun y => decide (y ∉ Probe.box o 2))
    (fun r mr => range_near mp r (List.mem_filter.mp mr).1) lo w.2
  refine paid hn e m mp hole ?_ x
  intro r mr
  by_cases t : r ∈ Probe.box o 2
  · exact retain (p:=r) l v (eq r t)
  exact s _ (List.mem_filter.mpr ⟨mr,decide_eq_true t⟩)

private theorem shield (hn : 20 ≤ n) (e : Edit n g) (m : q ∈ minus n g)
    (eq : Knows a (actual n g q) (blanks (sample q))) (lo : Fits a (actual n g q))
    (h : cheap (extrasAt (sample q) a o) (covers (extrasAt (sample q) a o)) = true) :
    Can n g q := by
  obtain ⟨D,sub,d,cov⟩ := certificate h
  refine ⟨q,m,by unfold close;omega,cover hn e m _ D ?_ d ?_ cov⟩
  · intro p mp near
    let r : Point := (p.1+6-q.1,p.2+6-q.2)
    unfold close at near
    have e1 : pos q r = p := by simp only [pos,r,Prod.ext_iff];omega
    have rbox : r ∈ Probe.box o 2 :=
      (Probe.box_iff (by decide : 2 ≤ o.1 ∧ 2 ≤ o.2)).mpr
        (by simp only [r,o,Probe.within];omega)
    have mem : pos q r ∈ plus n g := by rw [e1];exact mp
    have t := inside rbox
    have z : sample q r.1 r.2 = 0 :=
      (reference_bit hn e m r (by omega) (List.mem_append.mpr (.inl mem))).trans
        (extras_mem.mp mem).2.2.2
    have x := eq r (List.mem_filter.mpr ⟨rbox,beq_iff_eq.mpr z⟩)
    simp only [actual,Prod.eta,mem,ite_true] at x
    exact ⟨r,List.mem_filter.mpr ⟨rbox,by simp [z,x]⟩,e1⟩
  intro r u
  obtain ⟨mem,z⟩ := List.mem_filter.mp (sub u)
  simp only [Bool.and_eq_true,beq_iff_eq] at z
  have t := lo r.1 r.2
  apply Classical.byContradiction
  intro no
  simp only [actual,Prod.eta,no,ite_false,z.1,z.2] at t
  split at t <;> omega

private theorem saved_case (hn : 20 ≤ n) (e : Edit n g) (m : q ∈ minus n g)
    (eq : Knows a (actual n g q) (blanks (sample q))) (lo : Fits a (actual n g q))
    (h : saved (sample q) a = true) : Can n g q := by
  simp only [saved,Bool.or_eq_true] at h
  rcases h with h|h
  · exact shield hn e m eq lo h
  obtain ⟨b,l,v,s,x⟩ := completion hn e m (solve (sample q)) (xs:=old (sample q))
    (fun r mr => range_near core r (List.mem_filter.mp mr).1) lo h
  refine solved hn e m ?_ v x
  intro r mr
  by_cases z : sample q r.1 r.2 = 0
  · exact retain (p:=r) l v (eq r (List.mem_filter.mpr ⟨mr,beq_iff_eq.mpr z⟩))
  by_cases rr : r = o
  · subst r
    have no : q ∉ plus n g := by
      intro u
      have := (extras_mem.mp u).2.2.2
      have := (holes_mem.mp m).2.2.1
      omega
    have g0 : actual n g q o.1 o.2 = 0 := by
      have hw : pos q (o.1,o.2) = q := centre q
      simp [actual,hw,m,no]
    exact Nat.le_antisymm (v _ _) (by rw [g0];exact Nat.zero_le _)
  have bit : sample q r.1 r.2 = 1 := by
    have u : sample q r.1 r.2 ≤ 1 := by
      unfold sample
      split
      · exact (Fold.Strip.template_law 0).bin _ _
      exact Nat.zero_le _
    omega
  exact s _ (List.mem_filter.mpr ⟨mr,by simp [bit,rr]⟩)

/-- A cheap hole within distance two of a selected extremal hole. -/
theorem two_near (hn : 20 ≤ n) (e : Edit n g) (positive : 0 < (minus n g).length) :
    ∃ left q, First left n g q ∧ (if left then q.1 ≤ q.2+4 else q.2+4 ≤ q.1) ∧
      ∃ p ∈ minus n g, close q p ∧ ∃ D : Point → Prop, count (plus n g) D ≤ 2 ∧
        legal n (undo n g D (fun y => y=p)) := by
  obtain ⟨left,q,m,cut⟩ := extreme positive
  refine ⟨left,q,m,cut,?_⟩
  have nw := e.support _ (List.mem_append.mpr (.inr m.1))
  unfold NW at nw
  have h := verified left q (by omega) (by omega) cut
  have r : pos q o ∈ minus n g := by rw [centre];exact m.1
  have z : sample q o.1 o.2 = 1 :=
    (reference_bit hn e m.1 o (by decide) (List.mem_append.mpr (.inr r))).trans
      (holes_mem.mp r).2.2.1
  simp [verify,z] at h
  obtain ⟨a,_,v,s,t⟩ := completion hn e m.1 (saved (sample q)) (xs:=blanks (sample q))
    (fun r mr => range_near core r (List.mem_filter.mp mr).1) (base hn e m) h
  exact saved_case hn e m.1 s v t

/-- Every nonempty set of ordinary NW deletions admits a restoration at cost ≤ 2. -/
theorem two (hn : 20 ≤ n) (e : Edit n g) (pos : 0 < (minus n g).length) :
    ∃ q ∈ minus n g, ∃ D : Point → Prop, count (plus n g) D ≤ 2 ∧
      legal n (undo n g D (fun y => y=q)) := by
  obtain ⟨_,_,_,_,p,m,_,d⟩ := two_near hn e pos
  exact ⟨p,m,d⟩

end GuardStrips.SquareHall.RigidCut.Cost.Twin
