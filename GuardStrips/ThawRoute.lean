import GuardStrips.Thaw

/-! # One extra reservation per active component on a residual board

Only the edges active *after* the restoration are needed.  The graph
used here links all bank requests, but a path starting at offset ≥5
can never get into the negative bank.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1200000
variable {n : Nat} {g : Field} {qs : List Point}

inductive Reach (n : Nat) (g : Field) : Point → Point → Prop
  | refl (p) : Reach n g p p
  | edge {p q} : p ∈ requests n g → banks n p → q ∈ minus n g →
      Active n g p q → Reach n g p q
  | symm {p q} : Reach n g p q → Reach n g q p
  | trans {p q r} : Reach n g p q → Reach n g q r → Reach n g p r

theorem Reach.side {p q : Point} (a : Reach n g p q) :
    5 ≤ delta n p ↔ 5 ≤ delta n q := by
  induction a with
  | refl => exact Iff.rfl
  | edge _ b _ e =>
    have := delta_step (n:=n) (active_close e)
    unfold banks at b
    omega
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem saved (hn : 20≤n) (ok : legal n g)
    (good : ∀ q ∈ qs, 5≤delta n q ∧ delta n q≤10 ∧ ¬Bank.rare n q)
    (sep : ∀ q ∈ qs, ∀ z ∈ qs, Reach n g q z → q=z)
    (A : Point → Prop) :
    count (select (requests n g) (banks n)) A ≤
      count (minus n g) (fun z =>
        near (select (requests n g) (banks n)) (Active n g) A z ∧ z ∉ qs) := by
  induction qs generalizing A with
  | nil =>
    simp only [List.not_mem_nil,not_false_eq_true,and_true]
    exact Nat.le_trans (active_outer hn ok A) (Nat.le_refl _)
  | cons q qs ih =>
    let L := Reach n g q
    have h := ih (fun z m => good z (List.mem_cons_of_mem _ m))
      (fun z m y k => sep z (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ k))
      (fun p => ¬L p ∧ A p)
    obtain ⟨lo,hi,nr⟩ := good q List.mem_cons_self
    have t := Twin.active_reserve hn ok q lo hi nr (fun p => L p ∧ A p)
    rw [count_select (minus n g),Nat.add_zero] at t
    rw [←count_split (select (requests n g) (banks n)) L,←count_split (minus n g) L]
    rw [count_select (select (requests n g) (banks n)),count_select (select (requests n g) (banks n)),
      count_select (minus n g),count_select (minus n g)]
    apply Nat.add_le_add
    · refine Nat.le_trans t (count_mono ?_)
      rintro z k ⟨ne,p,m,⟨u,v⟩,e⟩
      have l : L z := u.trans (.edge (mem_select.mp m).1 (mem_select.mp m).2 k e)
      exact ⟨l,⟨p,m,v,e⟩,fun s => ne (sep q List.mem_cons_self z s l).symm⟩
    refine Nat.le_trans h (count_mono ?_)
    rintro z k ⟨⟨p,m,⟨u,v⟩,e⟩,ne⟩
    have l : ¬L z := fun s => u (s.trans
      (.symm (.edge (mem_select.mp m).1 (mem_select.mp m).2 k e)))
    refine ⟨l,⟨p,m,v,e⟩,?_⟩
    intro w
    rcases List.mem_cons.mp w with rfl|a
    · exact l (.refl _)
    exact ne a

end GuardStrips.SquareHall.Thaw
