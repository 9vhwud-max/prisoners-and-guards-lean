import GuardStrips.ReliefPhase

/-! # Phase pins for double charges and out-of-band owners -/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut Normal
variable {n : Nat} {f : Field} {R : Point → Point → Prop}
variable {P : Point → Prop} {F G L : Point → Point}
set_option maxHeartbeats 1400000

/-- A double charge requires all three comparison injections to use this
same hole, with actual bank and centre users. -/
theorem Allocation.users (h : Allocation n f R P F G L) (a : Plan n f G)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (d : r≠q) (e : G (L r) = G (L q)) :
    delta n (G (L r)) = 5 ∧
      ∀ i : Nat, i≤2 → ∃ z ∈ requests n f, G z = G (L r) ∧ sector n z=i := by
  obtain ⟨x,w,mw,eq,j,k⟩ := h.twice a mr u mq v d e
  have ne : sector n (L r) ≠ sector n (L q) := fun b => d (h.unique r mr u q mq v e b)
  refine ⟨x,?_⟩
  intro i hi
  by_cases s : sector n (L r)=i
  · exact ⟨L r,(h.label _ mr u).base.mem,rfl,s⟩
  by_cases t : sector n (L q)=i
  · exact ⟨L q,(h.label _ mq v).base.mem,e.symm,t⟩
  have c := color n (L r)
  have l := color n (L q)
  have z := color n w
  exact ⟨w,mw,eq,by omega⟩

theorem Allocation.double_phase (h : Allocation n f R P F G L) (a : Plan n f G)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (d : r≠q) (e : G (L r) = G (L q)) :
    delta n (G (L r)) = 5 ∧ (phase n (G (L r)) = 0 ∨ phase n (G (L r)) = 3) ∧
      ∃ z ∈ requests n f, G z=G (L r) ∧ delta n z = 9 := by
  obtain ⟨x,b⟩ := h.users a mr u mq v d e
  obtain ⟨z,mz,eq,j⟩ := b 0 (by decide)
  obtain ⟨my,active⟩ := a.maps.pay _ mz
  rw [eq] at my active
  have m := delta_step (n:=n) (active_close active)
  have := color n z
  have y : delta n z = 9 := by omega
  exact ⟨x,(active_phase mz my active (.inr (.inl ⟨x,y⟩))).2.1 x,z,mz,eq,y⟩

/-- For a terminal matching on *active* edges the only failures of
owner eligibility are constrained both by signed offset and by phase.
A chosen owner on the distance graph alone need not be active. -/
theorem Local.pinned {r x : Point} (h : Local n f (Active n f) P F G r x)
    (t : Terminal (requests n f) (minus n f) (Active n f) P F) :
    ∃ z ∈ requests n f, Reach (requests n f) (Active n f) P F r z ∧ P z ∧ F z=G x ∧
      sector n x≠sector n z ∧
      (band (sector n z) (delta n (G x)) ∨
        (Rare (delta n (G x)) (delta n z) ∧ delta n (G x) ≠ 5 ∧
          Options (delta n (G x)) (phase n (G x)))) := by
  obtain ⟨z,mz,l,b,e,ne,rng⟩ := h.owner
  refine ⟨z,mz,l,b,e,ne,?_⟩
  rcases rng with good|rest
  · exact .inl good
  have adj := (t.pay _ mz b).2
  rw [e] at adj
  have := color n z
  have := delta_step (n:=n) (active_close adj)
  have rare : Rare (delta n (G x)) (delta n z) := by unfold Rare; omega
  exact .inr ⟨rare,by omega,active_phase mz h.hole adj rare⟩

end GuardStrips.SquareHall.PathCharge
