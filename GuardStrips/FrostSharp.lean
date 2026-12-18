import GuardStrips.FrostWindow

/-! # Irredundant window rectangles

Minimise the surviving relation, not the exemptions at a single
centre. Each remaining edge is then forced at a *fixed* centre,
even if the exemptions at that centre are re-optimised. Both
one-site tests at that centre are sharp simultaneously. -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Rings Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {E H : Point → Prop} {p q z r s : Point}
  {R : Point → Point → Prop}

def Fits (n : Nat) (f : Field) (R : Point → Point → Prop) (z : Point)
    (E H : Point → Prop) :=
  ¬full n (allow (reference n) f E) z ∧ ¬full n (allow f (reference n) H) z ∧
  ∀ p ∈ plus n f, ∀ q ∈ minus n f, sees z p → sees z q → ¬E p → ¬H q → R p q

def erase (R : Point → Point → Prop) (p q x y : Point) :=
  (x,y) ≠ (p,q) ∧ R x y

structure Sharp (n : Nat) (f : Field) (R : Point → Point → Prop) : Prop where
  blocks : Blocks n f R
  tight : ∀ p ∈ plus n f, ∀ q ∈ minus n f, R p q → ¬Blocks n f (erase R p q)

private noncomputable def size (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  count ((plus n f).flatMap fun p => (minus n f).map fun q => (p,q)) (fun e => R e.1 e.2)

private theorem smaller (mp : p ∈ plus n f) (mq : q ∈ minus n f) (u : R p q) :
    size n f (erase R p q) < size n f R := by
  let xs := (plus n f).flatMap fun p => (minus n f).map fun q => (p,q)
  have m : (p,q) ∈ xs :=
    List.mem_flatMap.mpr ⟨p,mp,List.mem_map.mpr ⟨q,mq,rfl⟩⟩
  have h := count_split xs (fun e => e=(p,q)) (fun e => R e.1 e.2)
  rw [count_select,count_select] at h
  have v : 0 < count xs (fun e => e=(p,q) ∧ R e.1 e.2) := count_pos.mpr ⟨(p,q),m,rfl,u⟩
  change count xs (fun e => ¬e=(p,q) ∧ R e.1 e.2) < count xs (fun e => R e.1 e.2)
  omega

theorem Blocks.sharpen (h : Blocks n f R) :
    ∃ S, Sharp n f S ∧ ∀ p q, S p q → R p q := by
  generalize eq : size n f R = k
  induction k using Nat.strongRecOn generalizing R with
  | ind k ih =>
    by_cases tight : ∀ p ∈ plus n f, ∀ q ∈ minus n f, R p q → ¬Blocks n f (erase R p q)
    · exact ⟨R,⟨h,tight⟩,fun _ _ e => e⟩
    simp only [Classical.not_forall,Classical.not_not] at tight
    obtain ⟨p,m,q,l,r,a⟩ := tight
    obtain ⟨S,b,s⟩ := ih _ (show size n f (erase R p q) < k by rw [←eq]; exact smaller m l r) a rfl
    exact ⟨S,b,fun x y e => (s x y e).2⟩

theorem sharp_active (hn : 20≤n) (ok : legal n f) :
    ∃ R, Sharp n f R ∧ ∀ p q, R p q → Active n f p q :=
  (active_blocks hn ok).sharpen

/-- All admissible rectangles at this centre must contain this pair. -/
structure Forced (n : Nat) (f : Field) (R : Point → Point → Prop) (z p q : Point) : Prop where
  crowd : full n (unionBoard n f) z
  left : p ∈ plus n f
  right : q ∈ minus n f
  seesLeft : sees z p
  seesRight : sees z q
  needed : ∀ E H, Fits n f R z E H → ¬E p ∧ ¬H q

theorem Sharp.forced (h : Sharp n f R) (mp : p ∈ plus n f) (mq : q ∈ minus n f)
    (e : R p q) : ∃ z, Forced n f R z p q := by
  have bad := h.tight _ mp _ mq e
  unfold Blocks at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨z,v,no⟩ := bad
  have used (E H : Point → Prop) (k : Fits n f R z E H) :
      sees z p ∧ sees z q ∧ ¬E p ∧ ¬H q := by
    apply Classical.byContradiction
    intro a
    apply no
    refine ⟨E,H,k.1,k.2.1,?_⟩
    intro x mx y my s t l r
    refine ⟨?_,k.2.2 x mx y my s t l r⟩
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact a ⟨s,t,l,r⟩
  obtain ⟨E,H,k⟩ := h.blocks z v
  obtain ⟨s,t,_⟩ := used E H k
  exact ⟨z,v,mp,mq,s,t,fun X Y j => (used X Y j).2.2⟩

/-- At any forced incidence and for any admissible exemptions,
allowing just one additional endpoint makes its own side overfull. -/
theorem Forced.saturation (a : Forced n f R z p q) (k : Fits n f R z E H) :
    full n (allow (reference n) f (fun x => E x ∨ x=p)) z ∧
    full n (allow f (reference n) (fun y => H y ∨ y=q)) z := by
  constructor
  · apply Classical.byContradiction
    intro no
    have t : Fits n f R z (fun x => E x ∨ x=p) H :=
      ⟨no,k.2.1,fun x m y l s t u v => k.2.2 x m y l s t (fun g => u (.inl g)) v⟩
    exact (a.needed _ _ t).1 (.inr rfl)
  apply Classical.byContradiction
  intro no
  have t : Fits n f R z E (fun y => H y ∨ y=q) :=
    ⟨k.1,no,fun x m y l s t u v => k.2.2 x m y l s t u (fun g => v (.inl g))⟩
  exact (a.needed _ _ t).2 (.inr rfl)

/-- All pairs forced at a common centre span a rectangle in R. -/
theorem Forced.cross (a : Forced n f R z p q) (b : Forced n f R z r s) (h : Blocks n f R) :
    R p s ∧ R r q := by
  obtain ⟨E,H,k⟩ := h z a.crowd
  obtain ⟨l,u⟩ := a.needed E H k
  obtain ⟨v,w⟩ := b.needed E H k
  exact ⟨k.2.2 p a.left s b.right a.seesLeft b.seesRight l w,
    k.2.2 r b.left q a.right b.seesLeft a.seesRight v u⟩

end GuardStrips.SquareHall.RigidCut.Frost
