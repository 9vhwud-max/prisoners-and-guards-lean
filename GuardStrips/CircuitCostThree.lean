import GuardStrips.CircuitCostFront

/-! # Restoring the first hole always costs at most three insertions

Any remaining overload must see both the restored hole q and a
retained insertion. A covering deletion d at the same centre cancels
the extra neighbour. The special case of the centre q itself is why
the table drops every insertion at distance one.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings Frost Front
set_option maxHeartbeats 1600000

variable {n : Nat} {g : Field} {q : Point} {R : List Point}

theorem shield_legal (hn : 20 ≤ n) (ok : legal n g) (m : q ∈ minus n g)
    (sub : R ⊆ plus n g) (cov : Shields n g q R) :
    legal n (undo n g (fun x => x ∈ R) (fun x => x=q)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,v⟩ := failure ok bad
  obtain ⟨a,ma,r,_,kept,back,_,za,zr⟩ := influence hn ok v
  change r=q at back
  subst r
  obtain ⟨nz,d,md,zd⟩ := cov a ma kept z zr za
  let B := undo n g (fun x => x=d) (fun x => x=q)
  have dom (p : Point) (_ : p ∈ cells n) (_ : sees z p) :
      undo n g (fun x => x ∈ R) (fun x => x=q) p.1 p.2 ≤ B p.1 p.2 := by
    unfold B undo
    simp only [Prod.eta]
    split
    · exact Nat.zero_le _
    rename_i no
    rw [ite_eq_right (show ¬(p ∈ plus n g ∧ p=d) from
      fun yes => no ⟨yes.1,yes.2.symm ▸ md⟩)]
    exact Nat.le_refl _
  have u : full n B z := full_of_le v (undo_bits ok z v.1) dom
  have mq : q ∈ cells n := change_mem (List.mem_append.mpr (.inr m))
  have pd := sub md
  have xd : d ∈ cells n := change_mem (List.mem_append.mpr (.inl pd))
  have up : Raises n B (solo n g q) d := reinsert pd
  have atZ := up z v.1
  have gZ := restore m z v.1
  have one := u.2.1
  rw [ite_eq_right nz] at gZ
  have diff : z≠d := by
    intro eq
    subst z
    simp [B,undo,pd] at one
  rw [ite_eq_right diff] at atZ
  have lo := up.rim xd zd
  have hi := (restore m).rim mq zr
  rw [ite_eq_right (Ne.symm diff)] at lo
  rw [ite_eq_right (Ne.symm nz)] at hi
  have too := u.2.2
  obtain ⟨x,y⟩ := cells_mem.mp v.1
  rcases ok _ _ x y with a|⟨_,a⟩ <;> omega

theorem earliest_three (hn : 20 ≤ n) (e : Edit n g) (pos : 0 < (minus n g).length) :
    ∃ q ∈ minus n g, ∃ D : Point → Prop, count (plus n g) D ≤ 3 ∧
      legal n (undo n g D (fun r => r=q)) := by
  obtain ⟨q,m⟩ := earliest pos
  obtain ⟨ds,b,s,h⟩ := triple hn e m
  refine ⟨q,m.1,fun p => p ∈ ds,?_,shield_legal hn e.ok m.1 s h⟩
  exact Nat.le_trans ((select_nodup (extras_nodup _ _ _) _).length_le_of_subset
    (fun _ u => (mem_select.mp u).2)) b

end GuardStrips.SquareHall.RigidCut.Cost
