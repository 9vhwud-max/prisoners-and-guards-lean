import GuardStrips.ReliefDouble

/-! # Paying only for occupied collisions of actual assignments

This bound uses images of three injections, rather than all possible
neighbours in three regions. It applies to any choice of the plan and
any terminal matching. Distinct labels split into first and second
bills according to their sector order; no third bill exists.
-/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut
variable {n : Nat} {f : Field} {R : Point → Point → Prop}
variable {P : Point → Prop} {F G L : Point → Point}
set_option maxHeartbeats 1200000

def collision (n : Nat) (f : Field) (G : Point → Point) (y : Point) :=
  ∃ x ∈ requests n f, ∃ w ∈ requests n f, G x=y ∧ G w=y ∧ sector n x ≠ sector n w

def twin (n : Nat) (f : Field) (G : Point → Point) (y : Point) :=
  delta n y=5 ∧ (phase n y=0 ∨ phase n y=3) ∧
  (∀ i : Nat, i≤2 → ∃ w ∈ requests n f, G w=y ∧ sector n w=i) ∧
  (∃ z ∈ requests n f, G z=y ∧ pin n z)

def occupied (n : Nat) (f : Field) (P : Point → Prop) (F G : Point → Point) (y : Point) :=
  Used (requests n f) P F y ∧ collision n f G y

private def smaller (n : Nat) (f : Field) (P : Point → Prop) (G L : Point → Point)
    (r : Point) := ∃ q ∈ requests n f, ¬P q ∧ G (L r)=G (L q) ∧ sector n (L r)<sector n (L q)

private theorem split_pair (h : Allocation n f R P F G L)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (e : G (L r) = G (L q))
    (lt : sector n (L r) < sector n (L q)) :
    smaller n f P G L r ∧ ¬smaller n f P G L q := by
  refine ⟨⟨q,mq,v,e,lt⟩,?_⟩
  rintro ⟨s,ms,b,i,l⟩
  rcases h.capacity mr u mq v ms b e (e.trans i) with a|a|a
  · subst q; omega
  · subst s; omega
  · subst s; omega

private theorem inject (h : Allocation n f R P F G L)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (e : G (L r) = G (L q))
    (same : smaller n f P G L r ↔ smaller n f P G L q) : r=q := by
  by_cases lt : sector n (L r) < sector n (L q)
  · obtain ⟨a,b⟩ := split_pair h mr u mq v e lt
    exact False.elim (b (same.mp a))
  by_cases gt : sector n (L q) < sector n (L r)
  · obtain ⟨a,b⟩ := split_pair h mq v mr u e.symm gt
    exact False.elim (b (same.mpr a))
  exact h.unique _ mr u _ mq v e (by omega)

private theorem locate_hole (h : Allocation n f R P F G L)
    {r : Point} (mr : r ∈ requests n f) (u : ¬P r) :
    G (L r) ∈ minus n f ∧ occupied n f P F G (G (L r)) := by
  have v := h.label _ mr u
  obtain ⟨z,mz,_,a,b,_⟩ := v.owner
  obtain ⟨w,mw,d,e⟩ := v.base.conflict
  exact ⟨v.hole,⟨z,mz,a,b⟩,w,mw,L r,v.base.mem,d,rfl,e⟩

theorem tally (g : Graph n f R) (a : Plan n f G)
    (t : Terminal (requests n f) (minus n f) R P F) :
    defect (requests n f) (minus n f) R ≤
      count (minus n f) (occupied n f P F G) +
      count (minus n f) (fun y => occupied n f P F G y ∧ twin n f G y) := by
  obtain ⟨J,h⟩ := allocate g a t
  have nd : (requests n f).Nodup := select_nodup (extras_nodup _ _ _) _
  rw [t.exact_loss nd (holes_nodup _ _ _),
    ←count_split (requests n f) (smaller n f P G J),
    count_select (requests n f) (smaller n f P G J),
    count_select (requests n f) (fun r => ¬smaller n f P G J r),Nat.add_comm]
  apply Nat.add_le_add
  · apply inject_count nd (fun r => G (J r))
    · exact fun _ m p => locate_hole h m p.2
    · exact fun _ m p _ k j e => inject h m p.2 k j.2 e (iff_of_false p.1 j.1)
  · apply inject_count nd (fun r => G (J r))
    · rintro r mr ⟨⟨q,mq,v,e,l⟩,u⟩
      have d : r≠q := by intro eq; subst q;omega
      obtain ⟨m,c⟩ := locate_hole h mr u
      obtain ⟨b,j⟩ := h.users a mr u mq v d e
      obtain ⟨_,r1,_⟩ := h.double_phase a mr u mq v d e
      obtain ⟨z,mz,zq,p,_⟩ := h.double_pin a mr u mq v d e
      exact ⟨m,c,b,r1,j,z,mz,zq,p⟩
    · exact fun _ m p _ k j e => inject h m p.2 k j.2 e (iff_of_true p.1 j.1)

/-- Upper bound for the regular defect not requiring a terminal
matching as input. Each genuine triple image costs two, not three. -/
theorem fixed_plan (a : Plan n f G) :
    Bridge.debt n f ≤ count (minus n f) (collision n f G) + count (minus n f) (twin n f G) := by
  obtain ⟨P,F,t⟩ := terminal (requests n f) (minus n f) close
  refine Nat.le_trans (tally (distance n f) a t) (Nat.add_le_add ?_ ?_)
  · exact count_mono (fun _ _ h => h.2)
  · exact count_mono (fun _ _ h => h.2)

end GuardStrips.SquareHall.PathCharge
