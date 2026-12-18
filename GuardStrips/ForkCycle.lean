import GuardStrips.ForkLocal

/-! # Exact alternating obstruction for every binary cut

A projection keeps at least one pair from each minimal overfull
restoration. Pairs must be distinct unless that restoration is a
singleton. No geometric pairs unrelated to actual atoms are required.
-/
namespace GuardStrips.SquareHall.RigidCut.ForkLocal
open Hall Rings Fork
set_option maxHeartbeats 1000000

variable {n : Nat} {f : Field} (a : Cut n f)
  {P : Bool → Point → Point → Prop} {i : Bool} {x y : Point}

def pair (T : Point → Prop) (x y : Point) :=
  T x ∧ T y ∧ (x = y → ∀ q, T q → q=x)

def edge (i : Bool) (x y : Point) :=
  ∃ z T, Atom a i z T ∧ pair T x y

structure Projection (P : Bool → Point → Point → Prop) : Prop where
  symm : ∀ i x y, P i x y → P i y x
  localPair : ∀ i x y, P i x y → edge a i x y
  covers : ∀ i z T, Atom a i z T → ∃ x y, pair T x y ∧ P i x y

private theorem flip {T : Point → Prop} (h : pair T x y) : pair T y x :=
  ⟨h.2.1,h.1,fun e q u => (h.2.2 e.symm q u).trans e.symm⟩

private theorem pick {T : Point → Prop} (h : T x) : ∃ y, pair T x y := by
  by_cases u : ∃ y, T y ∧ y≠x
  · obtain ⟨y,m,e⟩ := u
    exact ⟨y,h,m,fun eq => False.elim (e eq.symm)⟩
  exact ⟨x,h,h,fun _ y m => Classical.byContradiction (fun e => u ⟨y,m,e⟩)⟩

theorem maximal : Projection a (edge a) := by
  refine ⟨?_,fun _ _ _ h => h,?_⟩
  · rintro j p q ⟨z,T,h,e⟩
    exact ⟨z,T,h,flip e⟩
  intro j z T h
  obtain ⟨p,m⟩ := occupied a h
  obtain ⟨q,e⟩ := pick m
  exact ⟨p,q,e,z,T,h,e⟩

theorem geometry (e : edge a i x y) :
    pool a x ∧ pool a y ∧ close x y ∧
    (x = y → ¬legal n (board a i (fun r => r=x))) := by
  obtain ⟨z,T,h,p⟩ := e
  have u := visible a h p.1
  have v := visible a h p.2.1
  refine ⟨h.shared _ p.1,h.shared _ p.2.1,?_,?_⟩
  · unfold sees at *
    unfold close
    omega
  intro eq ok
  exact impossible ok (increase a (fun r _ _ t => p.2.2 eq r t) h.crowd)

/-- The obstruction does not depend on how the representative
pair in each atom was chosen. -/
theorem chains (c : Canonical n f) (h : Projection a P) :
    ∃ q, pool a q ∧ Split P q := by
  have onH (i x y) (e : P i x y) := (geometry a (h.localPair i x y e)).1
  obtain ⟨q,s⟩ := double h.symm (minus n f) (fun i x y e => (onH i x y e).1) (by
    intro g
    obtain ⟨i,z,T,t,b⟩ := block a c g
    obtain ⟨x,y,p,e⟩ := h.covers i z T t
    exact ⟨i,x,y,e,b x p.1,b y p.2.1⟩)
  obtain ⟨r,v⟩ := s.1.origin (by simp)
  exact ⟨q,onH _ _ _ v,s⟩

/-- On an arbitrary board, an exact alternative, not a relaxation:
one may choose the representative pairs to suit the assignment. -/
theorem alternative :
    (∃ g : Point → Bool, ∀ j, legal n (board a j (part a g j))) ↔
    (∃ P, Projection a P ∧ ∀ q, ¬Split P q) := by
  constructor
  · rintro ⟨g,ok⟩
    let S := fun j x y => edge a j x y ∧ (g x ≠ j ∨ g y ≠ j)
    refine ⟨S,⟨?_,fun _ _ _ h => h.1,?_⟩,consistent g ?_⟩
    · exact fun j x y h => ⟨(maximal a).symm j x y h.1,h.2.symm⟩
    · intro j z T h
      have d : ∃ x, T x ∧ g x ≠ j := by
        apply Classical.byContradiction
        intro no
        apply impossible (ok j) (z:=z)
        exact increase a (fun x _ _ m => ⟨h.shared x m,
          Classical.byContradiction (fun e => no ⟨x,m,e⟩)⟩) h.crowd
      obtain ⟨x,m,e⟩ := d
      obtain ⟨y,p⟩ := pick m
      exact ⟨x,y,p,⟨z,T,h,p⟩,.inl e⟩
    · exact fun _ _ _ h t => h.2.resolve_left (fun b => b t)
  rintro ⟨S,h,no⟩
  have d : ∃ g : Point → Bool, ∀ i x y, S i x y → g x = i → g y ≠ i := by
    apply Classical.byContradiction
    intro fail
    have v : ∀ g : Point → Bool, ∃ i x y, S i x y ∧ g x = i ∧ g y = i := by
      intro g
      apply Classical.byContradiction
      intro u
      exact fail ⟨g,fun i x y e p q => u ⟨i,x,y,e,p,q⟩⟩
    obtain ⟨q,s⟩ := double h.symm (minus n f)
      (fun i x y e => (geometry a (h.localPair i x y e)).1.1) v
    exact no q s
  obtain ⟨g,u⟩ := d
  refine ⟨g,?_⟩
  intro j
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,w⟩ := failure a.ok bad
  obtain ⟨T,t,b⟩ := atom_of_bad a (T:=part a g j) (fun _ m => m.1) w
  obtain ⟨x,y,p,e⟩ := h.covers j z T t
  exact u j x y e (b x p.1).2 (b y p.2.1).2

end GuardStrips.SquareHall.RigidCut.ForkLocal
