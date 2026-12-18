import GuardStrips.FoldRank
import GuardStrips.FoldFloor

/-! # Five suffices for the actual reference

Unlike the generic six-occupant argument, the number of variable
positions here is bounded using a lower bound on template occupancy.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

private def nine (z : Point) : List Point :=
  let a := fun i j => (z.1+i-1,z.2+j-1)
  [a 0 0,a 1 0,a 2 0,a 0 1,a 2 1,a 0 2,a 1 2,a 2 2,a 1 1]

private def blank (p : Point) := decide (template p.1 p.2 = 0)

private theorem blanks (ps : List Point) :
    (ps.filter blank).length + (ps.map (fun p => template p.1 p.2)).sum = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have t := (Strip.template_law 0).bin p.1 p.2
    rw [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons]
    simp only [blank,decide_eq_true_eq]
    split <;> (try rw [List.length_cons]) <;> omega

theorem five_slots (z : Point) (hx : 1≤z.1) (hy : 1≤z.2) :
    ((nine z).filter blank).length ≤ 5 := by
  have l := floor_four z hx hy
  have u := blanks (nine z)
  have w : (nine z).length = 9 := rfl
  rw [w] at u
  have s : ((nine z).map fun p => template p.1 p.2).sum =
      around (fun i j => template (z.1+i-1) (z.2+j-1)) + template z.1 z.2 := by
    simp only [nine,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,around,
      Nat.add_sub_cancel]
    omega
  omega

variable {n : Nat} {f : Field} {s : Point → Prop}

private theorem five_pins {z : Point} (hx : 1≤z.1) (hy : 1≤z.2)
    (bad : ¬check (pattern n f s) z) :
    ∃ xs : List Point, xs.length ≤ 5 ∧ (∀ a ∈ xs, a ∈ plus n f ∧ s a) ∧
      ¬check (pattern n f (fun p => p ∈ xs)) z := by
  obtain ⟨xs,l,v,h⟩ := pin ((nine z).filter blank) n f s
  let t := fun p => p ∈ xs
  refine ⟨xs,Nat.le_trans l (five_slots z hx hy),v,?_⟩
  have g (p : Point) (m : p ∈ nine z) :
      pattern n f s p.1 p.2 ≤ pattern n f t p.1 p.2 := by
    by_cases b : template p.1 p.2 = 0
    · exact h t (fun _ j => j) p (List.mem_filter.mpr ⟨m,decide_eq_true b⟩)
    have one : pattern n f s p.1 p.2 ≤ 1 := pattern_binary _ _ _ _ _
    by_cases d : erases n f p
    · simp only [pattern,Prod.eta,ite_eq_left d,Nat.le_refl]
    have low : 1 ≤ pattern n f t p.1 p.2 := by
      simp only [pattern,Prod.eta,ite_eq_right d]
      split <;> omega
    exact Nat.le_trans one low
  let a := fun i j => (z.1+i-1,z.2+j-1)
  have rel (i j : Nat) (m : a i j ∈ nine z) :
      pattern n f s (z.1+i-1) (z.2+j-1) ≤ pattern n f t (z.1+i-1) (z.2+j-1) :=
    g _ m
  have m := rel 1 1 (by simp [a,nine])
  have u : around (fun i j => pattern n f s (z.1+i-1) (z.2+j-1)) ≤
      around (fun i j => pattern n f t (z.1+i-1) (z.2+j-1)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact rel _ _ (by simp [a,nine])
  change ¬check (pattern n f t) z
  unfold check test at bad ⊢
  dsimp only at bad ⊢
  omega

theorem five_block (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bad : ¬Feasible n f s) : ∃ xs, Block n f xs ∧ xs.length ≤ 5 ∧ ∀ a ∈ xs, s a := by
  by_cases u : Unique n f s
  · have no : ¬Admissible n f s := fun h => bad ⟨u,h⟩
    rw [global_iff supp] at no
    obtain ⟨z,g⟩ := Classical.not_forall.mp no
    have r := Classical.not_imp.mp g
    have t := Classical.not_imp.mp r.2
    obtain ⟨xs,l,sub,h⟩ := five_pins r.1 t.1 t.2
    exact ⟨xs,⟨by omega,fun a m => (sub a m).1,fun e =>
      h ((global_iff supp).mp e.2 z r.1 t.1)⟩,l,fun a m => (sub a m).2⟩
  apply Classical.byContradiction
  intro no
  apply u
  intro a m v b l w later
  apply no
  refine ⟨[a,b],⟨by simp,?_,?_⟩,by simp,?_⟩
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  · exact fun good => good.1 a m (by simp) b l (by simp) later
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> assumption

theorem rank_five (supp : ∀ p ∈ changeSet n f (reference n), NW n p) :
    Feasible n f s ↔ ∀ xs, Block n f xs → xs.length ≤ 5 → ∃ a ∈ xs, ¬s a := by
  refine ⟨fun h xs b _ => (rank_six supp).mp h xs b,?_⟩
  intro hit
  apply Classical.byContradiction
  intro bad
  obtain ⟨xs,b,l,h⟩ := five_block supp bad
  obtain ⟨a,m,v⟩ := hit xs b l
  exact v (h a m)

end GuardStrips.SquareHall.Fold
