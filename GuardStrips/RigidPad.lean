import GuardStrips.RigidBridge

/-! Every period of a cylinder can be cut open and flanked by two blank
columns. This loses no points relative to the chosen period. -/
namespace GuardStrips.Rigid

variable {h L : Nat}

private def segment (x : Nat → Col h) (j n : Nat) :=
    (List.range' j n).map x ++ [blank h]

private theorem prefix_ok (x : Nat → Col h)
    (ok : ∀ j, good (some (x (j+2))) (x (j+1)) (some (x j)) = true) (j n : Nat) :
    checkFrom (some (x j)) (segment x (j+1) n) := by
  induction n generalizing j with
  | zero =>
    simp [segment,checkFrom]
  | succ n ih =>
    have eq : segment x (j+1) (n+1) = x (j+1) :: segment x (j+2) n := by
      simp [segment,List.range'_succ]
    rw [eq,checkFrom]
    refine ⟨?_,ih (j+1)⟩
    cases n with
    | zero =>
      change good (some (blank h)) (x (j+1)) (some (x j)) = true
      exact good_blank_left (ok j)
    | succ n =>
      simpa [segment,List.range'_succ] using ok j

private theorem segment_score (x : Nat → Col h) (j n : Nat) :
    score (segment x j n) = sum n (fun i => pop (x (j+i))) := by
  have first (m : Nat) (g : Nat → Nat) : sum (m+1) g = g 0 + sum m (fun i => g (i+1)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sum_step,ih,sum_step]
      omega
  induction n generalizing j with
  | zero => simp [segment,score,sum]
  | succ n ih =>
    have eq : segment x j (n+1) = x j :: segment x (j+1) n := by
      simp [segment,List.range'_succ]
    rw [eq,score,ih,first]
    simp only [Nat.add_zero]
    congr 1
    apply sum_congr
    intro i _
    rw [show j+1+i=j+(i+1) by omega]

theorem pad_cylinder {f : Grid} (hh : 2 ≤ h) (cy : Cylinder f h L) :
    ∃ x : Board h, GuardStrips.Valid (L+2) x ∧ score x = total h L f := by
  let x := encode h f
  have matchB (i j : Nat) (hi : i<h) : decode x i j = f i j := encode_bit cy.bin hi _
  have ok (j : Nat) : good (some (x (j+2))) (x (j+1)) (some (x j)) = true :=
    (good_triple hh x f matchB j).mpr
      ⟨cy.top j,fun i hi => cy.body i j hi, cy.bottom j⟩
  refine ⟨blank h :: segment x 1 L, ⟨?_,?_,?_⟩,?_⟩
  · simp [segment]
  · exact good_blank _ _
  · exact weaken (prefix_ok x ok 0 L)
  rw [score,pop_blank,Nat.zero_add,segment_score]
  rw [board_count L x f matchB]
  suffices e : ∀ n : Nat, sum n (fun i => pop (x (1+i))) + pop (x 0) =
      sum n (fun i => pop (x i)) + pop (x n) by
    have a := e L
    have b : x L = x 0 := by
      apply Fin.ext
      unfold x encode
      have r (i : Nat) : f i L = f i 0 := by simpa using cy.px i 0
      have u : (fun i => decide (f i L = 1)) = fun i => decide (f i 0 = 1) := by
        funext i; rw [r]
      exact congrArg (fun g : Nat → Bool =>
        (BitVec.ofBoolListLE ((List.range h).map g)).toNat) u
    rw [b] at a
    omega
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_step,sum_step,Nat.add_comm 1 n]
    omega

end GuardStrips.Rigid