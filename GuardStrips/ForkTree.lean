import GuardStrips.ForkCycle

/-! # Local release certificates for the original distance graph

Do not assume canonicality. A hole left missing in both children
costs at most one. All releases are checked on the two actual boards.
The rule iterates; it is not specific to a binary choice of regions. -/
namespace GuardStrips.SquareHall.RigidCut.ForkLocal
open Hall Rings Fork DrainBoard Bridge Wing
set_option maxHeartbeats 1200000

variable {n : Nat} {f : Field} (a : Cut n f) (X : Point → Prop)
  (g : Point → Bool) {P : Bool → Point → Point → Prop}

def rest (j : Bool) (q : Point) := part a g j q ∧ ¬X q
noncomputable abbrev child (j : Bool) := board a j (rest a X g j)
def restrict (X : Point → Prop) (S : Bool → Point → Point → Prop) (i : Bool) (x y : Point) :=
  S i x y ∧ ¬X x ∧ ¬X y

theorem assign (h : Projection a P) (no : ∀ q, ¬Split (restrict X P) q) :
    ∃ b : Point → Bool, ∀ j, legal n (child a X b j) := by
  have d : ∃ b : Point → Bool, ∀ i x y, restrict X P i x y → b x = i → b y ≠ i := by
    apply Classical.byContradiction
    intro fail
    have v : ∀ b : Point → Bool, ∃ i x y, restrict X P i x y ∧ b x = i ∧ b y = i := by
      intro b
      apply Classical.byContradiction
      intro u
      exact fail ⟨b,fun i x y e p q => u ⟨i,x,y,e,p,q⟩⟩
    obtain ⟨q,s⟩ := double (P:=restrict X P)
      (fun i x y e => ⟨h.symm i x y e.1,e.2.2,e.2.1⟩) (minus n f)
      (fun i x y e => (geometry a (h.localPair i x y e.1)).1.1) v
    exact no q s
  obtain ⟨b,u⟩ := d
  refine ⟨b,?_⟩
  intro j
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,w⟩ := failure a.ok bad
  obtain ⟨T,t,r⟩ := atom_of_bad a (T:=rest a X b j) (fun _ m => m.1.1) w
  obtain ⟨x,y,p,e⟩ := h.covers j z T t
  have m := r x p.1
  have k := r y p.2.1
  exact u j x y ⟨e,m.2,k.2⟩ m.1.2 k.1.2

theorem child_request (j : Bool) (p : Point) :
    p ∈ requests n (child a X g j) ↔ p ∈ requests n f ∧ a.side p = j := by
  unfold child board requests
  rw [mem_select,mem_select,undo_plus]
  grind

theorem child_hole (j : Bool) (q : Point) (m : q ∈ minus n (child a X g j)) :
    q ∈ minus n f ∧ hits a j q ∧ ¬rest a X g j q := by
  obtain ⟨u,h⟩ := undo_minus.mp m
  exact ⟨u,Classical.byContradiction (fun v => h (.inl v)),fun v => h (.inr v)⟩

theorem doubled (q : Point) (u : q ∈ minus n (child a X g true))
    (v : q ∈ minus n (child a X g false)) : pool a q ∧ X q := by
  obtain ⟨m,h,r⟩ := child_hole a X g _ q u
  obtain ⟨_,k,s⟩ := child_hole a X g _ q v
  have t : pool a q := ⟨m,h,k⟩
  refine ⟨t,?_⟩
  apply Classical.byContradiction
  intro no
  cases e : g q with
  | true => exact r ⟨⟨t,e⟩,no⟩
  | false => exact s ⟨⟨t,e⟩,no⟩

private theorem combine (l : List Point) (A B C D : Point → Prop)
    (u : ∀ q, A q → C q) (v : ∀ q, B q → C q) (w : ∀ q, A q → B q → D q) :
    count l A + count l B ≤ count l C + count l D := by
  classical
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [count_cons,count_cons,count_cons,count_cons]
    specialize u x; specialize v x; specialize w x
    split <;> split <;> split <;> split <;> first | omega | grind

noncomputable abbrev cost := count (minus n f) (fun q => pool a q ∧ X q)

noncomputable abbrev gap (n : Nat) (f : Field) := defect (requests n f) (minus n f) close

theorem charge : gap n f ≤ cost a X + gap n (child a X g true) + gap n (child a X g false) := by
  apply defect_le_iff.mpr
  intro Q
  let F := fun j => child a X g j
  let paid := fun j q => q ∈ minus n (F j) ∧ near (requests n (F j)) close Q q
  have sub (j : Bool) (q : Point) (e : paid j q) : near (requests n f) close Q q := by
    obtain ⟨_,p,m,u,v⟩ := e
    exact ⟨p,((child_request a X g j p).mp m).1,u,v⟩
  have each (j : Bool) : count (requests n f) (fun p => a.side p = j ∧ Q p) ≤
      count (minus n f) (paid j) + gap n (F j) := by
    refine Nat.le_trans ?_ (Nat.le_trans (defect_condition (requests n (F j)) (minus n (F j)) close Q)
      (Nat.add_le_add_right ?_ _))
    · apply (select_nodup (select_nodup (extras_nodup _ _ _) _) _).length_le_of_subset
      intro p m
      obtain ⟨x,y,z⟩ := mem_select.mp m
      exact mem_select.mpr ⟨(child_request a X g j p).mpr ⟨x,y⟩,z⟩
    apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
    intro q m
    obtain ⟨h,d⟩ := mem_select.mp m
    exact mem_select.mpr ⟨(child_hole a X g j q h).1,h,d⟩
  have k := combine (minus n f) _ _ _ _ (sub true) (sub false)
    (fun q u v => doubled a X g q u.1 v.1)
  have e := count_split (requests n f) (fun p => a.side p = true) Q
  rw [count_select (requests n f),count_select (requests n f)] at e
  have eq : (fun p => ¬a.side p = true ∧ Q p) = (fun p => a.side p = false ∧ Q p) := by
    funext p; cases a.side p <;> simp
  rw [eq] at e
  have := each true
  have := each false
  change count (requests n f) Q ≤ _ + (cost a X + gap n (F true) + gap n (F false))
  unfold cost
  omega

end GuardStrips.SquareHall.RigidCut.ForkLocal
