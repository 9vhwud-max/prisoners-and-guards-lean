import GuardStrips.FoldGlobal
import GuardStrips.FoldSix
import GuardStrips.FoldQuotient

/-! # Exact loss is a transversal number of rank at most six

Vertices are actual source additions, not their phases. The two kinds
of forbidden sets are duplicate phases and local occupancy failures.
All holes are kept throughout. No search oracle is used in this file.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

def Feasible (n : Nat) (f : Field) (s : Point → Prop) :=
  Unique n f s ∧ Admissible n f s

def Block (n : Nat) (f : Field) (xs : List Point) :=
  xs.length ≤ 6 ∧ xs ⊆ plus n f ∧ ¬Feasible n f (fun p => p ∈ xs)

def Hits (n : Nat) (f : Field) (D : Point → Prop) :=
  ∀ xs, Block n f xs → ∃ a ∈ xs, D a

variable {n : Nat} {f : Field} {s t : Point → Prop}

theorem Feasible.down (ok : Feasible n f s) (le : ∀ p ∈ plus n f, t p → s p) :
    Feasible n f t :=
  ⟨fun a m v b l w => ok.1 a m (le a m v) b l (le b l w),thin ok.2 le⟩

/-- Each specified occupied site needs at most one original addition
to force it, even if several aliases of this site were selected. -/
theorem pin (ps : List Point) (n : Nat) (f : Field) (s : Point → Prop) :
    ∃ xs : List Point, xs.length ≤ ps.length ∧ (∀ a ∈ xs, a ∈ plus n f ∧ s a) ∧
      ∀ t : Point → Prop, (∀ a ∈ xs, t a) → ∀ p ∈ ps,
        pattern n f s p.1 p.2 ≤ pattern n f t p.1 p.2 := by
  induction ps with
  | nil => exact ⟨[],by simp⟩
  | cons p ps ih =>
    obtain ⟨xs,len,sub,h⟩ := ih
    by_cases c : inserts n f s p
    · obtain ⟨a,m,v,g⟩ := c
      refine ⟨a::xs,by simp [len],?_,?_⟩
      · intro b u
        rcases List.mem_cons.mp u with rfl|l
        · exact ⟨m,v⟩
        exact sub b l
      intro t kept q uq
      rcases List.mem_cons.mp uq with rfl|l
      · have i : inserts n f t q := ⟨a,m,kept _ (by simp),g⟩
        have j : inserts n f s q := ⟨a,m,v,g⟩
        simp only [pattern,Prod.eta,ite_eq_left i,ite_eq_left j,Nat.le_refl]
      exact h t (fun b u => kept b (List.mem_cons_of_mem _ u)) q l
    refine ⟨xs,by simp only [List.length_cons];omega,sub,?_⟩
    intro t kept q uq
    rcases List.mem_cons.mp uq with rfl|l
    · simp only [pattern,Prod.eta,ite_eq_right c]
      have z := (Strip.template_law 0).bin q.1 q.2
      split
      · exact Nat.le_refl _
      split <;> omega
    exact h t kept q l

theorem small_block (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bad : ¬Feasible n f s) : ∃ xs, Block n f xs ∧ ∀ a ∈ xs, s a := by
  by_cases u : Unique n f s
  · have no : ¬Admissible n f s := fun h => bad ⟨u,h⟩
    rw [global_iff supp] at no
    obtain ⟨z,g⟩ := Classical.not_forall.mp no
    have r := Classical.not_imp.mp g
    have t := Classical.not_imp.mp r.2
    obtain ⟨ps,len,force⟩ := six (pattern_binary n f s) t.2
    obtain ⟨xs,l,sub,h⟩ := pin ps n f s
    refine ⟨xs,⟨by omega,fun a m => (sub a m).1,?_⟩,fun a m => (sub a m).2⟩
    exact fun good => force _ (h (fun a => a ∈ xs) (fun _ m => m))
      ((global_iff supp).mp good.2 z r.1 t.1)
  apply Classical.byContradiction
  intro no
  apply u
  intro a m v b l w later
  apply no
  refine ⟨[a,b],⟨by simp,?_,?_⟩,?_⟩
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  · exact fun good => good.1 a m (by simp) b l (by simp) later
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> assumption

theorem rank_six (supp : ∀ p ∈ changeSet n f (reference n), NW n p) :
    Feasible n f s ↔ Hits n f (fun p => ¬s p) := by
  constructor
  · intro ok xs e
    apply Classical.byContradiction
    intro no
    exact e.2.2 (ok.down (fun a _ m => Classical.byContradiction (fun h => no ⟨a,m,h⟩)))
  intro hit
  apply Classical.byContradiction
  intro bad
  obtain ⟨xs,b,h⟩ := small_block supp bad
  obtain ⟨a,m,v⟩ := hit xs b
  exact v (h a m)

theorem attainment (n : Nat) (f : Field) :
    ∃ s, Feasible n f s ∧ ∀ t, Feasible n f t → loss n f s ≤ loss n f t := by
  suffices go : ∀ b : Nat, ∀ r, Feasible n f r → loss n f r = b →
      ∃ s, Feasible n f s ∧ ∀ t, Feasible n f t → loss n f s ≤ loss n f t by
    exact go _ (fun _ => False)
      ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩ rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro r ok e
    by_cases h : ∃ t, Feasible n f t ∧ loss n f t < b
    · obtain ⟨t,u,v⟩ := h
      exact ih _ v t u rfl
    exact ⟨r,ok,fun t p => e ▸ Nat.le_of_not_gt (fun l => h ⟨t,p,by omega⟩)⟩

end GuardStrips.SquareHall.Fold
