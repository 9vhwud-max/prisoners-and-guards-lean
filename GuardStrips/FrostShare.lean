import GuardStrips.FrostSharp

/-! # Forced sharing and the local ownership test

For a canonical counterexample one can pass to sharp rectangles
inside Active. The nonempty least overloaded set survives there;
each member has two forced incidences of different colours. Trying
to give every hole just one colour must fail in a *single* window,
regardless of how the holes are labelled. -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Hall.Drain Rings Wing Bridge DrainBoard
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {R : Point → Point → Prop} {q : Point}

def tone (n : Nat) (p : Point) : Nat :=
  if -3 ≤ delta n p ∧ delta n p ≤ 3 then 0
  else if 4 ≤ delta n p ∧ delta n p ≤ 8 then 1 else 2

theorem colours (a : Safe.pool n f R q) :
    ∃ p ∈ requests n f, ∃ r ∈ requests n f, R p q ∧ R r q ∧ tone n p ≠ tone n r := by
  have pair {A B : Point → Prop}
      (l : near (select (requests n f) A) R (fun _ => True) q)
      (r : near (select (requests n f) B) R (fun _ => True) q)
      (d : ∀ x y, A x → B y → tone n x ≠ tone n y) :
      ∃ x ∈ requests n f, ∃ y ∈ requests n f, R x q ∧ R y q ∧ tone n x ≠ tone n y := by
    obtain ⟨x,m,_,e⟩ := l
    obtain ⟨y,k,_,b⟩ := r
    obtain ⟨u,v⟩ := mem_select.mp m
    obtain ⟨s,t⟩ := mem_select.mp k
    exact ⟨x,u,y,s,e,b,d x y v t⟩
  rcases a.2 with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> apply pair l r <;>
    simp only [tone,Hearth.mid,belt,DrainBoard.outer] <;>
    intro x y s t <;> split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

/-- The two forced centres need not be distinct. -/
theorem Sharp.dual (h : Sharp n f R) (a : Safe.pool n f R q) :
    ∃ p r z w, Forced n f R z p q ∧ Forced n f R w r q ∧ tone n p ≠ tone n r := by
  obtain ⟨p,m,r,k,e,b,d⟩ := colours a
  obtain ⟨z,u⟩ := h.forced (mem_select.mp m).1 a.1 e
  obtain ⟨w,v⟩ := h.forced (mem_select.mp k).1 a.1 b
  exact ⟨p,r,z,w,u,v,d⟩

theorem subpool (s : ∀ p q, R p q → Active n f p q) (a : Safe.pool n f R q) :
    sharedSet n f q := by
  have up {A : Point → Prop} (m : near (select (requests n f) A) R (fun _ => True) q) :
      near (select (requests n f) A) (Active n f) (fun _ => True) q := by
    obtain ⟨p,k,t,e⟩ := m
    exact ⟨p,k,t,s p q e⟩
  refine ⟨a.1,?_⟩
  rcases a.2 with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨up l,up r⟩
  · exact .inr (.inl ⟨up l,up r⟩)
  exact .inr (.inr ⟨up l,up r⟩)

/-- The residual common set may shrink, but cannot disappear. -/
theorem sharp_obstruction (c : Canonical n f) :
    ∃ R, Sharp n f R ∧ (∀ p q, R p q → Active n f p q) ∧
      Safe n f R ∧ 0 < count (minus n f) (Safe.pool n f R) ∧
      load n f R (Safe.pool n f R) = count (minus n f) (Safe.pool n f R) + 1 ∧
      ∀ q, Safe.pool n f R q → sharedSet n f q ∧
        ∃ p r z w, Forced n f R z p q ∧ Forced n f R w r q ∧ tone n p ≠ tone n r := by
  obtain ⟨R,h,s⟩ := sharp_active c.large c.ok
  have t := h.blocks.safe c.large c.ok
  have a := t.frozen c
  exact ⟨R,h,s,t,a.1,a.2.1,fun _ k => ⟨subpool s k,h.dual k⟩⟩

/-- Any nonconstant colouring of requests, not just the three sectors. -/
theorem ownership {α : Type} (c : Canonical n f) (colour owner : Point → α)
    (varied : ∃ p ∈ requests n f, ∃ r ∈ requests n f, colour p ≠ colour r) :
    ∃ z, full n (unionBoard n f) z ∧ ∀ i,
      full n (allow (reference n) f (fun p => colour p ≠ i)) z ∨
      full n (allow f (reference n) (fun q => owner q ≠ i)) z := by
  apply Classical.byContradiction
  intro no
  let G := fun p q => colour p = owner q
  have b : Blocks n f G := by
    intro z v
    have t := mt (fun h => Exists.intro z (And.intro v h)) no
    obtain ⟨i,d⟩ := Classical.not_forall.mp t
    refine ⟨fun p => colour p ≠ i,fun q => owner q ≠ i,
      fun h => d (.inl h),fun h => d (.inr h),?_⟩
    intro p _ q _ _ _ x y
    exact (Classical.not_not.mp x).trans (Classical.not_not.mp y).symm
  have v := (b.safe c.large c.ok).circuit c
  obtain ⟨p,m,r,k,d⟩ := varied
  obtain ⟨q,_,⟨x,_,⟨_,u⟩,e⟩,y,_,⟨_,w⟩,a⟩ :=
    v.connected (fun x => colour x = colour p)
      (count_pos.mpr ⟨p,m,trivial,rfl⟩) (count_pos.mpr ⟨r,k,trivial,Ne.symm d⟩)
  exact w (a.trans (e.symm.trans u))

theorem sector_ownership (c : Canonical n f) (owner : Point → Nat) :
    ∃ z, full n (unionBoard n f) z ∧ ∀ i,
      full n (allow (reference n) f (fun p => tone n p ≠ i)) z ∨
      full n (allow f (reference n) (fun q => owner q ≠ i)) z := by
  obtain ⟨q,m,_⟩ := (active_safe c.large c.ok).shared c
  obtain ⟨p,a,r,b,_,_,d⟩ := colours m
  exact ownership c _ _ ⟨p,a,r,b,d⟩

end GuardStrips.SquareHall.RigidCut.Frost
