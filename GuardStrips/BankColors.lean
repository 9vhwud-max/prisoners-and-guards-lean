import GuardStrips.BankFinish

/-! One reservation per family of disconnected right-bank edges. A
colouring is just a labelling constant along these edges, not a proper
graph colouring. No computation of components is needed in the theorem. -/
namespace GuardStrips.SquareHall.Bank
open Rings Hall Wing Bridge

variable {n : Nat} {f : Field} {Q : Point → Prop} {c : Point → Nat} {qs : List Point}

def Coloring (n : Nat) (f : Field) (Q : Point → Prop) (c : Point → Nat) :=
  ∀ p ∈ requests n f, east n Q p → ∀ z ∈ minus n f, close p z → c p = c z

structure Reps (n : Nat) (f : Field) (Q : Point → Prop) (c : Point → Nat)
    (qs : List Point) : Prop where
  valid : ∀ q ∈ qs, q ∈ minus n f ∧ ordinary n f Q q
  sep : ∀ q ∈ qs, ∀ z ∈ qs, c q = c z → q=z
  nd : qs.Nodup

theorem multi_cut (hn : 20≤n) (ok : legal n f) (color : Coloring n f Q c)
    (choice : Reps n f Q c qs) (A : Point → Prop)
    (le : ∀ p ∈ requests n f, A p → east n Q p) :
    count (requests n f) A ≤ count (minus n f)
      (fun z => near (requests n f) close A z ∧ z∉qs) := by
  induction qs generalizing A with
  | nil =>
    simp only [List.not_mem_nil,not_false_eq_true,and_true]
    have a := movable_cut hn ok (fun p => regular n p ∧ A p)
      (fun p m t => outer_movable t.1 (.inr (le p (mem_select.mpr ⟨m,t.1⟩) t.2).1))
    unfold requests
    rw [count_select]
    refine Nat.le_trans a (count_mono ?_)
    rintro t _ ⟨p,v,⟨b,d⟩,e⟩
    exact ⟨p,mem_select.mpr ⟨v,b⟩,d,e⟩
  | cons q qs ih =>
    let L := fun p => c p = c q
    have tail : Reps n f Q c qs :=
      ⟨fun z a => choice.valid z (List.mem_cons_of_mem _ a),
        fun z a y b => choice.sep z (List.mem_cons_of_mem _ a) y (List.mem_cons_of_mem _ b),
        (List.nodup_cons.mp choice.nd).2⟩
    have H := ih tail (fun p => ¬L p ∧ A p) (fun p m t => le p m t.2)
    have R : rightSet n f (fun p => L p ∧ A p) := fun p m t => (le p m t.2).1
    obtain ⟨m,j,v⟩ := choice.valid q List.mem_cons_self
    have U := reserve_cut hn ok R (q:=q) (fun d => v ((span R m d).2 j.2.1))
    rw [← count_split (requests n f) L,← count_split (minus n f) L]
    rw [count_select (requests n f), count_select (requests n f),
      count_select (minus n f),count_select (minus n f)]
    apply Nat.add_le_add
    · refine Nat.le_trans U (count_mono ?_)
      rintro z h ⟨⟨p,g,⟨u,w⟩,a⟩,e⟩
      have eq : L z := (color p g (le p g w) z h a).symm.trans u
      refine ⟨eq,⟨p,g,w,a⟩,fun k => e (choice.sep _ k _ List.mem_cons_self eq)⟩
    · refine Nat.le_trans H (count_mono ?_)
      rintro z h ⟨⟨p,g,⟨u,w⟩,a⟩,e⟩
      have ne : ¬ L z := fun k => u ((color p g (le p g w) z h a).trans k)
      refine ⟨ne,⟨p,g,w,a⟩,?_⟩
      intro k
      rcases List.mem_cons.mp k with rfl|b
      · exact ne rfl
      exact e b

theorem multi_reserve (hn : 20≤n) (ok : legal n f) (color : Coloring n f Q c)
    (choice : Reps n f Q c qs) :
    ∃ J : Point → Point,
      (∀ p ∈ requests n f, east n Q p → J p ∈ minus n f ∧ close p (J p) ∧ J p∉qs) ∧
      (∀ p ∈ requests n f, east n Q p → ∀ t ∈ requests n f, east n Q t → J p=J t → p=t) := by
  have cut : Condition (select (requests n f) (east n Q)) (minus n f)
      (fun p t => close p t ∧ t∉qs) 0 := by
    intro B
    rw [count_select,Nat.add_zero]
    refine Nat.le_trans (multi_cut hn ok color choice _ (fun _ _ e => e.1)) (count_mono ?_)
    rintro t m ⟨⟨p,v,⟨b,d⟩,a⟩,z⟩
    exact ⟨p,mem_select.mpr ⟨v,b⟩,d,a,z⟩
  obtain ⟨J,a,b⟩ := perfect (select_nodup (select_nodup (extras_nodup _ _ _) _) _)
    (holes_nodup _ _ _) cut
  exact ⟨J,fun p m d => a p (mem_select.mpr ⟨m,d⟩),
    fun p m d t u v => b p (mem_select.mpr ⟨m,d⟩) t (mem_select.mpr ⟨u,v⟩)⟩

end GuardStrips.SquareHall.Bank
