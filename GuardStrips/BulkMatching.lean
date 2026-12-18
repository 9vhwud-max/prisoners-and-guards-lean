import GuardStrips.BulkGeometry
import GuardStrips.CylinderHall
import GuardStrips.SquareHallMatching
import GuardStrips.HallPorts

/-! Simultaneous saturation on the ordinary disagreement graph.
The only unmatched extras may be chosen on a fixed 35-diagonal belt.
The closer of the optimal solutions has an alternating route out of
every patch of disagreements, for EVERY valid interior injection. -/
namespace GuardStrips.SquareHall
open Rings Hall Arms
variable {n : Nat} {f : Field}

theorem bulk_exists (hn : 20 ≤ n) (ok : legal n f) : ∃ J, Bulk n f J := by
  obtain ⟨F,h,i,_⟩ := Exchange.matching n hn f ok (Witness.plan n)
  exact ⟨_,project hn ok F h i⟩

theorem inject_count {xs ys : List Point} {a b : Point → Prop} (nd : xs.Nodup)
    (J : Point → Point)
    (h : ∀ q ∈ xs, a q → J q ∈ ys ∧ b (J q))
    (i : ∀ q ∈ xs, a q → ∀ r ∈ xs, a r → J q = J r → q=r) :
    count xs a ≤ count ys b := by
  have nd' : ((select xs a).map J).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (select_nodup nd a)
    exact fun {x y} hx hy ne eq => ne (i x (mem_select.mp hx).1 (mem_select.mp hx).2
      y (mem_select.mp hy).1 (mem_select.mp hy).2 eq)
  have sub : (select xs a).map J ⊆ select ys b := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact mem_select.mpr (h q (mem_select.mp hq).1 (mem_select.mp hq).2)
  simpa only [count,List.length_map] using nd'.length_le_of_subset sub

/-- Saturate every hole and every extra off the belt with ONE matching. -/
structure Routed (n : Nat) (f : Field) (F : Point → Point) : Prop where
  left : ∀ h ∈ minus n f, F h ∈ plus n f ∧ close h (F h)
  inj : ∀ h ∈ minus n f, ∀ z ∈ minus n f, F h = F z → h=z
  right : ∀ e ∈ plus n f, 18 ≤ gap n e → ∃ h ∈ minus n f, F h=e

theorem route_optimal (hn : 20 ≤ n) (ok : legal n f) (opt : total n f = Digits.square n) :
    ∃ F, Routed n f F := by
  obtain ⟨J,b⟩ := bulk_exists hn ok
  obtain ⟨F,l,i⟩ := perfect (holes_nodup n f (reference n)) (extras_nodup n f (reference n))
    (optimal_condition (by omega) ok (BandRepair.repaired_legal n hn) opt)
  obtain ⟨H,a,c,d⟩ := ports (p:=fun q => 18 ≤ gap n q) F J l i
    (fun q h e => ⟨(b.valid q h e).1,close_comm.mp (b.valid q h e).2⟩) b.inj
  exact ⟨H,a,c,d⟩

/-- For a closest optimum any prescribed belt extra can be reserved. -/
theorem route_avoid (hn : 20 ≤ n) (ok : legal n f) (s : Strict n f (reference n))
    (q : Point) (belt : gap n q < 18) :
    ∃ F, Routed n f F ∧ ∀ h ∈ minus n f, F h ≠ q := by
  obtain ⟨J,b⟩ := bulk_exists hn ok
  obtain ⟨F,l,i⟩ := s.injection q
  let R := fun h e => e ≠ q ∧ close h e
  have v : ∀ h ∈ minus n f, F h ∈ plus n f ∧ R h (F h) := l
  have w : ∀ e ∈ plus n f, 18 ≤ gap n e → J e ∈ minus n f ∧ R (J e) e := by
    intro e h d
    exact ⟨(b.valid _ h d).1,by intro t; subst e; omega,close_comm.mp (b.valid _ h d).2⟩
  obtain ⟨H,a,c,d⟩ := ports F J v i w b.inj
  exact ⟨H,⟨fun x hx => ⟨(a x hx).1,(a x hx).2.2⟩,c,d⟩,fun x hx => (a x hx).2.1⟩

def free (n : Nat) (f : Field) (F : Point → Point) (e : Point) :=
  ¬∃ h ∈ minus n f, F h=e

noncomputable def portsLeft (n : Nat) (f : Field) (F : Point → Point) :=
  count (plus n f) fun e => gap n e < 18 ∧ free n f F e

theorem Routed.account {F : Point → Point} (a : Routed n f F) (hn : 20 ≤ n) (ok : legal n f) :
    total n f = total n (reference n) + portsLeft n f F := by
  let hit := fun e => ∃ h ∈ minus n f, F h=e
  have nd : ((minus n f).map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (holes_nodup n f (reference n))
    exact fun {x y} hx hy ne eq => ne (a.inj x hx y hy eq)
  have perm : ((minus n f).map F).Perm (select (plus n f) hit) := by
    apply (List.perm_ext_iff_of_nodup nd (select_nodup (extras_nodup n f (reference n)) hit)).mpr
    intro y
    rw [List.mem_map,mem_select]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(a.left x hx).1,x,hx,rfl⟩
    · exact fun h => h.2
  have A : (minus n f).length = count (plus n f) hit := by
    simpa only [count,List.length_map] using perm.length_eq
  have B : portsLeft n f F = count (plus n f) (fun e => ¬hit e) := by
    apply count_congr
    intro e he
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_of_not_ge fun v => h (a.right e he v),h⟩⟩
  have C : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance ok (BandRepair.repaired_legal n hn)
  have := count_complement (plus n f) hit
  omega

/-- Walk from an extra via its interior mate and any adjacent extra,
stopping at the first belt extra. The inductive definition forces a
finite walk; there is no assumption that the graph is acyclic. -/
inductive Exit (n : Nat) (f : Field) (J : Point → Point) : Point → Prop where
  | stop {q} : q ∈ plus n f → gap n q < 18 → Exit n f J q
  | step {q z} : q ∈ plus n f → 18 ≤ gap n q → close (J q) z → Exit n f J z → Exit n f J q

theorem escape {J : Point → Point} (b : Bulk n f J) (s : Strict n f (reference n)) :
    (∀ h ∈ minus n f, ∃ e ∈ plus n f, close h e ∧ Exit n f J e) ∧
    (∀ e ∈ plus n f, Exit n f J e) := by
  let stuck := fun h => ¬∃ e ∈ plus n f, close h e ∧ Exit n f J e
  let bad := near (minus n f) close stuck
  have no {q} (mem : q ∈ plus n f) (h : bad q) : ¬ Exit n f J q := by
    obtain ⟨i,_,k,edge⟩ := h
    exact fun path => k ⟨q,mem,edge,path⟩
  have far {q} (mem : q ∈ plus n f) (h : bad q) : 18 ≤ gap n q :=
    Nat.le_of_not_gt (fun t => no mem h (.stop mem t))
  have back : count (plus n f) bad ≤ count (minus n f) stuck := by
    apply inject_count (extras_nodup n f _) J
    · intro q h k
      refine ⟨(b.valid q h (far h k)).1,?_⟩
      rintro ⟨e,_,adj,exit⟩
      exact no h k (.step h (far h k) adj exit)
    · exact fun q h k r t v => b.inj q h (far h k) r t (far t v)
  have reach : ∀ h ∈ minus n f, ∃ e ∈ plus n f, close h e ∧ Exit n f J e := by
    intro h hh
    apply Classical.byContradiction
    intro fail
    exact Nat.not_lt_of_ge back (s stuck (count_pos.mpr ⟨h,hh,fail⟩))
  refine ⟨reach,?_⟩
  intro q h
  by_cases d : gap n q < 18
  · exact .stop h d
  obtain ⟨z,_,e,k⟩ := reach (J q) (b.valid q h (by omega)).1
  exact .step h (by omega) e k

end GuardStrips.SquareHall
