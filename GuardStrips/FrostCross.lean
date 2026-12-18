import GuardStrips.FrostSolo

/-! # Incomparable blockers in an actual one-hole restoration -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Rings Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {q : Point}

private theorem minimal {z : Point} (a : Blocker n f q z) :
    ∃ u, Blocker n f q u ∧ ∀ w, Blocker n f q w →
      count (requests n f) (sees u) ≤ count (requests n f) (sees w) := by
  generalize t : count (requests n f) (sees z) = k
  induction k using Nat.strongRecOn generalizing z with
  | ind k ih =>
    by_cases opt : ∀ w, Blocker n f q w → k ≤ count (requests n f) (sees w)
    · exact ⟨z,a,t.symm ▸ opt⟩
    simp only [Classical.not_forall,Nat.not_le] at opt
    obtain ⟨w,b,h⟩ := opt
    exact ih _ h b rfl

/-- A light hole forces a two-by-two identity submatrix of the
visibility relation between blockers and actual requests. -/
theorem crossed (c : Canonical n f) (m : q ∈ minus n f) :
    Heavy n f q ∨
    ∃ z w, Blocker n f q z ∧ Blocker n f q w ∧ z ≠ w ∧
      ∃ p ∈ requests n f, ∃ r ∈ requests n f, p ≠ r ∧
        sees z p ∧ ¬sees w p ∧ sees w r ∧ ¬sees z r := by
  rcases incompatible c m with h|⟨missed,u,_,a,_⟩
  · exact .inl h
  obtain ⟨z,b,opt⟩ := minimal a
  obtain ⟨p,mp,s,_⟩ := b.2.2.2
  obtain ⟨w,d,k⟩ := missed p mp
  refine .inr ⟨z,w,b,d,fun e => k (e ▸ s),p,mp,?_⟩
  apply Classical.byContradiction
  intro no
  have le : count (requests n f) (sees w) ≤
      count (requests n f) (fun r => ¬r=p ∧ sees z r) := by
    apply count_mono
    intro r mr l
    have e : p≠r := fun g => k (g.symm ▸ l)
    exact ⟨Ne.symm e,Classical.byContradiction (fun h => no ⟨r,mr,e,s,k,l,h⟩)⟩
  have t := count_split (requests n f) (fun r => r=p) (sees z)
  rw [count_select (requests n f) (fun r => r=p),
    count_select (requests n f) (fun r => ¬r=p)] at t
  have pos : 0 < count (requests n f) (fun r => r=p ∧ sees z r) :=
    count_pos.mpr ⟨p,mp,rfl,s⟩
  have h := opt w d
  omega

end GuardStrips.SquareHall.RigidCut.Frost
