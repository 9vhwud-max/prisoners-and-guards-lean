import GuardStrips.RigidCylinder

/-! Rigidity at the cylinder bound. A pair of identical alternating rows at
the left end of one block forces the whole pair across the cylinder. In
the other three rows every erased full-row site forces a two-for-two switch.
No hypothesis on the width of the perturbed region is needed. -/
namespace GuardStrips.Rigid.Bank

set_option maxHeartbeats 800000
variable {f : Grid} {L h : Nat}

private theorem pair_check :
    (stage 5).all (fun t => decide (t.a%2=t.b%2 → HH t)) = true := by native_decide

private theorem triple_check :
    (stage 2).all (fun t => decide (t.a = t.c ∧
      (t.a/4%2 = 0 → t.b/2%2 = 1 ∧ t.b/8%2 = 1))) = true := by native_decide

private theorem phase_check :
    (stage 5).all (fun t => decide (HH t → t.c/4%2 = 0 → t.a/4%2 = 1)) = true := by native_decide

attribute [local irreducible] stage

private theorem bits (b : Binary f) (i j : Nat) :
    mask f i j%2 = f i j ∧ mask f i j/2%2 = f i (j+1) ∧
    mask f i j/4%2 = f i (j+2) ∧ mask f i j/8%2 = f i (j+3) := by
  have := b i j
  have := b i (j+1)
  have := b i (j+2)
  have := b i (j+3)
  unfold mask
  omega

def AtBound (f : Grid) (h L : Nat) := 5 * total h L f = (3*h+1)*L

structure Opt (f : Grid) (h L : Nat) : Prop where
  height : 2 ≤ h
  width : 3 ≤ L
  cy : Cylinder f h L
  exactCount : AtBound f h L

private theorem Opt.seen (o : Opt f h L) (i : Nat) :
    Seen (withSeam f h 0) i (stage i) := by
  have hh := o.height
  have hw := o.width
  have cy := o.cy
  have sat : Tight (withSeam f h 0) := by
    apply tight_of_eq (withSeam.bin cy 0) (withSeam.law hh hw cy 0)
      (by omega : 0 < L+L) (by omega : 0 < h+2)
      (withSeam.px cy 0) (withSeam.py f h 0)
    rw [withSeam.count cy 0, Nat.mul_add (h+2), Nat.add_mul]
    have eq := o.exactCount
    unfold AtBound at eq
    rw [Nat.add_mul,Nat.mul_assoc] at eq
    omega
  exact seen_stage (withSeam.bin cy 0) (by omega : 0 < L+L) (withSeam.px cy 0)
    (withSeam.law hh hw cy 0) sat (withSeam.hh f h 0) i

private theorem Opt.modSeen (o : Opt f h L) (i r : Nat) (a : 2 ≤ r) (_e : 5*i+r < h+2)
    (j : Nat) : window (withSeam f h 0) (5*i+r) j ∈ stage r := by
  have c : stage (5*i+r) = stage r := by
    clear _e
    induction i with
    | zero => simp
    | succ i ih => rw [show 5*(i+1)+r=5*i+r+5 by omega,cycle _ (by omega),ih]
  rw [← c]
  exact o.seen _ _

private theorem maskCore (f : Grid) (h i j : Nat) (u : i<h) :
    mask (withSeam f h 0) (i+2) j = mask f i j := by
  simp only [mask,withSeam.core f h 0 i u]

private theorem next (a b j x : Nat) (p : a%2=(j+x)%2) (q : a/2%2=b)
    (k : a=10 ∨ a=21) : b=(j+1+x)%2 := by omega

theorem Opt.pair (o : Opt f h L) (i a : Nat) (u : 5*i+4<h)
    (l : f (5*i+3) 0 = a%2) (r : f (5*i+4) 0 = a%2) (j : Nat) :
    f (5*i+3) j = (j+a)%2 ∧ f (5*i+4) j = (j+a)%2 := by
  induction j with
  | zero => simp [l,r]
  | succ j ih =>
    have y := of_decide_eq_true (List.all_eq_true.mp pair_check _ (o.modSeen i 5
      (by decide) (by omega) j))
    have a1 : mask (withSeam f h 0) (5*i+5) j = mask f (5*i+3) j :=
      maskCore f h (5*i+3) j (by omega)
    have a2 : mask (withSeam f h 0) (5*i+5+1) j = mask f (5*i+4) j :=
      maskCore f h (5*i+4) j u
    simp only [window,a1,a2,HH] at y
    obtain ⟨p,q,_,_⟩ := bits o.cy.bin (5*i+3) j
    obtain ⟨m,n,_,_⟩ := bits o.cy.bin (5*i+4) j
    have k := y (p.trans (ih.1.trans (ih.2.symm.trans m.symm)))
    rw [← k.1] at n
    exact ⟨next _ _ _ _ (p.trans ih.1) q k.2,next _ _ _ _ (p.trans ih.1) n k.2⟩

theorem Opt.switch (o : Opt f h L) (i j : Nat) (u : 5*i+2<h)
    (zero : f (5*i) (j+2) = 0 ∨ f (5*i+2) (j+2) = 0) :
    f (5*i) (j+2) = 0 ∧ f (5*i+2) (j+2) = 0 ∧
      f (5*i+1) (j+1) = 1 ∧ f (5*i+1) (j+3) = 1 := by
  have y := of_decide_eq_true (List.all_eq_true.mp triple_check _ (o.modSeen i 2
    (by decide) (by omega) j))
  have a2 : mask (withSeam f h 0) (5*i+2+1) j = mask f (5*i+1) j :=
    maskCore f h (5*i+1) j (by omega)
  simp only [window,a2,maskCore f h (5*i) j (by omega),maskCore f h (5*i+2) j u] at y
  have p := (bits o.cy.bin (5*i) j).2.2.1
  have q := (bits o.cy.bin (5*i+1) j).2.1
  have r := (bits o.cy.bin (5*i+1) j).2.2.2
  have s := (bits o.cy.bin (5*i+2) j).2.2.1
  rw [← p,← s,← y.1] at zero
  have z := y.2 (zero.elim id id)
  rw [← p,← s,← y.1,← q,← r]
  exact ⟨zero.elim id id,zero.elim id id,z⟩

theorem Opt.orientation (o : Opt f h L) (i j a : Nat) (u : 5*i+5<h)
    (l : f (5*i+3) 0 = a%2) (r : f (5*i+4) 0 = a%2)
    (z : f (5*i+5) (j+2) = 0) : (j+2+a)%2 = 1 := by
  have w := o.modSeen i 5 (by decide) (by omega) j
  have p := of_decide_eq_true (List.all_eq_true.mp pair_check _ w)
  have t := of_decide_eq_true (List.all_eq_true.mp phase_check _ w)
  have q : mask (withSeam f h 0) (5*i+5) j = mask f (5*i+3) j :=
    maskCore f h (5*i+3) j (by omega)
  have d : mask (withSeam f h 0) (5*i+5+1) j = mask f (5*i+4) j :=
    maskCore f h (5*i+4) j (by omega)
  simp only [window,q,d,maskCore f h (5*i+5) j u] at p t
  have A := bits o.cy.bin (5*i+3) j
  have B := bits o.cy.bin (5*i+4) j
  have e := o.pair i a (by omega) l r j
  have l1 := p (A.1.trans (e.1.trans (e.2.symm.trans B.1.symm)))
  have k := t l1 ((bits o.cy.bin (5*i+5) j).2.2.1.trans z)
  rw [A.2.2.1,(o.pair i a (by omega) l r (j+2)).1] at k
  exact k

end GuardStrips.Rigid.Bank
