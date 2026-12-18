import GuardStrips.BankReserve

/-! A non-switch shared hole can always be removed from the overlap
charge. This is a cutwise statement, including all subsets of requests. -/
namespace GuardStrips.SquareHall.Bank
open Rings Hall Wing Bridge

variable {n : Nat} {f : Field} {Q : Point → Prop} {q : Point}

def east (n : Nat) (Q : Point → Prop) := fun p => 9≤delta n p ∧ Q p

theorem banks_cut (hn : 20≤n) (ok : legal n f) (avoid : ¬Twin n f (east n Q) q)
    (r : 5≤delta n q) :
    count (requests n f) (fun p => banks n p ∧ Q p) ≤
    count (minus n f) (fun z => bankH n f Q z ∧ z≠q) := by
  let L := fun p => delta n p ≤ -3 ∧ Q p
  have left : count (requests n f) L ≤
      count (minus n f) (fun z => delta n z<5 ∧ bankH n f Q z ∧ z≠q) := by
    have a := joint_condition (n:=n) (f:=f) hn ok L (by
      rintro p _ ⟨t,_⟩; exact .inl (.inl t)) (fun _ => True)
    rw [Nat.add_zero,count_true] at a
    refine Nat.le_trans a (count_mono ?_)
    rintro z _ ⟨p,h,_,d⟩
    obtain ⟨m,l,u⟩ := mem_select.mp h
    have := delta_step (n:=n) d
    exact ⟨by omega,⟨p,m,⟨.inl l,u⟩,d⟩,fun e => by subst z; omega⟩
  have right : count (requests n f) (east n Q) ≤
      count (minus n f) (fun z => ¬delta n z<5 ∧ bankH n f Q z ∧ z≠q) := by
    have r' : rightSet n f (east n Q) := fun _ _ u => u.1
    refine Nat.le_trans (reserve_cut hn ok r' avoid) (count_mono ?_)
    rintro z _ ⟨⟨p,m,⟨t,s⟩,d⟩,e⟩
    have := delta_step (n:=n) d
    exact ⟨by omega,⟨p,m,⟨.inr t,s⟩,d⟩,e⟩
  rw [← count_split (requests n f) (fun p => delta n p ≤ -3),
    ← count_split (minus n f) (fun z => delta n z<5)]
  rw [count_select (requests n f),count_select (requests n f),count_select (minus n f),count_select (minus n f)]
  apply Nat.add_le_add
  · refine Nat.le_trans (count_mono ?_) left
    exact fun _ _ e => ⟨e.1,e.2.2⟩
  · refine Nat.le_trans (count_mono ?_) right
    exact fun _ _ e => ⟨e.2.1.resolve_left e.1,e.2.2⟩

theorem discount (hn : 20≤n) (ok : legal n f) (avoid : ¬Twin n f (east n Q) q)
    (r : 5≤delta n q) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        count (minus n f) (fun z => Bridge.joint n f Q z ∧ z≠q) := by
  have l := banks_cut hn ok avoid r
  have a := belt_bound (Ledge.interface_hall hn ok) Q
  have u : count (minus n f) (fun z => bankH n f Q z ∧ z≠q) +
      count (minus n f) (beltH n f Q) ≤
      count (minus n f) (near (requests n f) close Q) +
      count (minus n f) (fun z => Bridge.joint n f Q z ∧ z≠q) := by
    apply overlap
    · rintro z ⟨⟨p,m,⟨_,v⟩,e⟩,_⟩
      exact ⟨p,m,v,e⟩
    · rintro z ⟨_,p,m,⟨_,v⟩,e⟩
      exact ⟨p,m,v,e⟩
    · exact fun _ h1 h2 => ⟨joint_iff.mpr ⟨h1.1,h2⟩,h1.2⟩
  have x := count_split (requests n f) (banks n) Q
  rw [count_select,count_select (requests n f) (fun x => ¬banks n x)] at x
  have y := count_split (requests n f) (belt n) (fun p => ¬banks n p ∧ Q p)
  rw [count_select,count_select (requests n f) (fun x => ¬belt n x)] at y
  have b := count_mono (xs:=requests n f) (p:=fun p => belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => belt n p ∧ Q p) (fun _ _ h => ⟨h.1,h.2.2⟩)
  have c := count_mono (xs:=requests n f) (p:=fun p => ¬belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => core n p ∧ Q p) (by
      rintro p _ ⟨m,k,s⟩
      refine ⟨?_,s⟩
      unfold core;unfold belt at m;unfold banks at k;omega)
  omega

end GuardStrips.SquareHall.Bank
