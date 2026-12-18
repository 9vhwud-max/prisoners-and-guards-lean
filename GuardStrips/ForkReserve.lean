import GuardStrips.ForkFinal

/-! # A one-sided restriction of every projection

The complementary child need not lie in any known region. Instead
of matching its requests, use strict exchange on the canonical board.
The other child only has to meet a population bound with a prescribed
set of payments barred. -/
namespace GuardStrips.SquareHall.RigidCut.ForkLocal
open Rings Hall Wing Fork Bridge
set_option maxHeartbeats 1400000
variable {n : Nat} {f : Field} (a : Cut n f) {P : Bool → Point → Point → Prop}

def first (p : Point) := a.side p = true

theorem reserve (c : Canonical n f) (pr : Projection a P) (X : Point → Prop)
    (pay : ∀ g, legal n (child a X g true) →
      (requests n (child a X g true)).length ≤
        count (minus n (child a X g true)) (fun q => ¬X q)) :
    ∃ q, pool a q ∧ ¬X q ∧ Split (restrict X P) q := by
  by_cases k : ∃ q, Split (restrict X P) q
  · obtain ⟨q,s⟩ := k
    obtain ⟨r,e⟩ := s.1.origin (by simp)
    exact ⟨q,(geometry a (pr.localPair _ _ _ e.1)).1,e.2.1,s⟩
  obtain ⟨g,v⟩ := assign a X pr (fun q h => k ⟨q,h⟩)
  let D := fun p => a.side p ≠ false
  let F := restore a false (rest a X g false)
  have positive : 0 < count (plus n f) D := by
    obtain ⟨p,m,d⟩ := a.both true
    exact count_pos.mpr ⟨p,m,by unfold D; rw [d];decide⟩
  have h := c.exchange (D:=D) (F:=F) (v false) (by omega)
  have l : count (plus n f) D ≤ (requests n (child a X g true)).length := by
    apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
    intro p m
    obtain ⟨u,w⟩ := mem_select.mp m
    refine (child_request a X g true p).mpr ⟨by rw [c.regular_all]; exact u,?_⟩
    unfold D at w
    cases e : a.side p <;> simp_all
  have r : count (minus n (child a X g true)) (fun q => ¬X q) ≤ count (minus n f) F := by
    apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
    intro q m
    obtain ⟨u,w⟩ := mem_select.mp m
    have t := (child_hole a X g true q u).1
    refine mem_select.mpr ⟨t,?_⟩
    apply Classical.byContradiction
    intro no
    have b : q ∈ minus n (child a X g false) := undo_minus.mpr ⟨t,no⟩
    exact w (doubled a X g q u b).2
  have := Nat.le_trans l (Nat.le_trans (pay g (v true)) r)
  have := c.gain
  omega

theorem retained {X g p} (m : p ∈ requests n (child a X g true)) :
    p ∈ requests n f ∧ first a p := (child_request a X g true p).mp m

theorem central (c : Canonical n f) (pr : Projection a P)
    (l : ∀ p ∈ requests n f, first a p → Hearth.mid n p) :
    ∃ q, pool a q ∧ Hearth.flank n q ∧
      Split (restrict (fun y => ¬Hearth.flank n y) P) q := by
  let X := fun y => ¬Hearth.flank n y
  suffices ∃ q, pool a q ∧ ¬X q ∧ Split (restrict X P) q by
    obtain ⟨q,d,k,v⟩ := this
    exact ⟨q,d,Classical.not_not.mp k,v⟩
  apply reserve a c pr
  intro g ok
  have t := active_core c.large ok (fun _ => True)
  rw [count_true,Nat.add_zero] at t
  refine Nat.le_trans ?_ (Nat.le_trans t (Nat.le_trans (count_le _ _) ?_))
  · apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
    intro p m
    obtain ⟨u,v⟩ := retained a m
    obtain ⟨k,h⟩ := mem_select.mp m
    exact mem_select.mpr ⟨k,h,l p u v⟩
  exact count_mono (p:=Hearth.flank n) (fun _ _ h e => e h)

def beltZone (n : Nat) (q : Point) :=
  2 ≤ delta n q ∧ delta n q ≤ 10 ∧ ¬Bank.rare n q

theorem interface (c : Canonical n f) (pr : Projection a P)
    (l : ∀ p ∈ requests n f, first a p → belt n p) :
    ∃ q, pool a q ∧ beltZone n q ∧
      Split (restrict (fun y => ¬beltZone n y) P) q := by
  let X := fun y => ¬beltZone n y
  suffices ∃ q, pool a q ∧ ¬X q ∧ Split (restrict X P) q by
    obtain ⟨q,d,k,v⟩ := this
    exact ⟨q,d,Classical.not_not.mp k,v⟩
  apply reserve a c pr
  intro g ok
  have t := Twin.active_belt (Twin.certificate c.large) c.large ok (fun _ => True)
  rw [count_true,Nat.add_zero,count_select (minus n _)] at t
  refine Nat.le_trans ?_ (Nat.le_trans t (count_mono ?_))
  · apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
    intro p m
    obtain ⟨u,v⟩ := retained a m
    exact mem_select.mpr ⟨m,l p u v⟩
  rintro q _ ⟨⟨fl,nr⟩,p,m,_,e⟩ no
  apply no
  have d := (mem_select.mp m).2
  have s := delta_step (n:=n) (active_close e)
  have b := abs_gap n q
  unfold belt at d
  unfold Ledge.flank at fl
  refine ⟨?_,?_,nr⟩ <;> split at b <;> omega

theorem bank (c : Canonical n f) (pr : Projection a P)
    (l : ∀ p ∈ requests n f, first a p → banks n p) (qs : List Point)
    (good : ∀ q ∈ qs, 5≤delta n q ∧ delta n q≤10 ∧ ¬Bank.rare n q)
    (sep : ∀ g, legal n (child a (fun q => q ∈ qs) g true) →
      ∀ q ∈ qs, ∀ z ∈ qs, Thaw.Reach n (child a (fun y => y ∈ qs) g true) q z → q=z) :
    ∃ q, pool a q ∧ q ∉ qs ∧ Split (restrict (fun y => y ∈ qs) P) q := by
  apply reserve a c pr
  intro g ok
  have t := Thaw.saved c.large ok good (sep g ok) (fun _ => True)
  rw [count_true] at t
  refine Nat.le_trans ?_ (Nat.le_trans t (count_mono (fun _ _ h => h.2)))
  apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
  intro p m
  obtain ⟨u,v⟩ := retained a m
  exact mem_select.mpr ⟨m,l p u v⟩

theorem avoid_one (c : Canonical n f) (pr : Projection a P)
    (l : ∀ p ∈ requests n f, first a p → banks n p)
    (s : Point) (good : 5≤delta n s ∧ delta n s≤10 ∧ ¬Bank.rare n s) :
    ∃ q, pool a q ∧ q≠s ∧ Split (restrict (fun y => y ∈ [s]) P) q := by
  simpa only [List.mem_singleton] using
    bank a c pr l [s] (by simpa using good) (by simp)

end GuardStrips.SquareHall.RigidCut.ForkLocal
