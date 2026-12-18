import GuardStrips.LedgeHall
import GuardStrips.WingHall
import GuardStrips.HallCircuit

/-! Independent payments for the two outer wings and the positive
interface strip can only collide at a shared hole at offsets 5..10. -/
namespace GuardStrips.SquareHall.Bridge
open Rings Hall Wing
set_option maxHeartbeats 800000

variable {n : Nat} {f : Field}

def core (n : Nat) (p : Point) := -2 ≤ delta n p ∧ delta n p ≤ 3
def belt (n : Nat) (p : Point) := 4 ≤ delta n p ∧ delta n p ≤ 8
def banks (n : Nat) (p : Point) := delta n p ≤ -3 ∨ 9 ≤ delta n p

def bankH (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  near (requests n f) close (fun p => banks n p ∧ Q p) q

def beltH (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  Ledge.flank n q ∧ near (requests n f) close (fun p => belt n p ∧ Q p) q

def joint (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  5 ≤ delta n q ∧ delta n q ≤ 10 ∧
    near (requests n f) close (fun p => belt n p ∧ Q p) q ∧
    near (requests n f) close (fun p => 9 ≤ delta n p ∧ Q p) q

theorem abs_gap (n : Nat) (p : Point) :
    (gap n p : Int) = if 0 ≤ delta n p then delta n p else -delta n p := by
  let a := level n p.1
  let b := level n p.2
  change ((a-b+(b-a):Nat):Int) = if 0 ≤ (a:Int)-b then (a:Int)-b else -((a:Int)-b)
  split <;> omega

theorem joint_iff {Q q} :
    joint n f Q q ↔ bankH n f Q q ∧ beltH n f Q q := by
  constructor
  · rintro ⟨l,r,a,p,h,⟨d,t⟩,e⟩
    refine ⟨⟨p,h,⟨.inr d,t⟩,e⟩,?_,a⟩
    unfold Ledge.flank
    have z := abs_gap n q
    rw [ite_eq_left (by omega)] at z
    omega
  · rintro ⟨⟨p,h,⟨d,t⟩,e⟩,l,a⟩
    have pstep := delta_step (n:=n) e
    have w := a
    obtain ⟨x,_,⟨r,_⟩,b⟩ := w
    have xstep := delta_step (n:=n) b
    unfold belt at r
    unfold banks at d
    have u : 2 ≤ delta n q ∧ delta n q ≤ 10 := by
      unfold Ledge.flank at l
      have z := abs_gap n q
      rw [ite_eq_left (by omega)] at z
      omega
    exact ⟨by omega,by omega,a,p,h,⟨by omega,t⟩,e⟩

theorem joint_span {Q q} (h : joint n f Q q) :
    ∃ p ∈ requests n f, Q p ∧ 9 ≤ delta n p ∧ delta n p ≤ 14 ∧ close p q := by
  obtain ⟨_,e,_,p,hp,⟨l,a⟩,c⟩ := h
  have := delta_step (n:=n) c
  exact ⟨p,hp,a,l,by omega,c⟩

theorem overlap {α : Type} {xs : List α} {a b u j : α → Prop}
    (l : ∀ x, a x → u x) (r : ∀ x, b x → u x) (common : ∀ x, a x → b x → j x) :
    count xs a + count xs b ≤ count xs u + count xs j := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons,count_cons]
    have := l x
    have := r x
    have := common x
    split <;> split <;> split <;> split <;> grind

theorem bank_bound
    (h : Condition (select (requests n f) (banks n)) (minus n f) close 0)
    (Q : Point → Prop) :
    count (requests n f) (fun p => banks n p ∧ Q p) ≤
      count (minus n f) (bankH n f Q) := by
  have a := h Q
  rw [count_select,Nat.add_zero] at a
  refine Nat.le_trans a (count_mono ?_)
  rintro q _ ⟨p,hp,v,e⟩
  obtain ⟨m,d⟩ := mem_select.mp hp
  exact ⟨p,m,⟨d,v⟩,e⟩

/-- The interface injection cannot use the central pair of offsets. -/
theorem belt_bound
    (h : Condition (Ledge.asks n f) (Ledge.pays n f) close 0) (Q : Point → Prop) :
    count (requests n f) (fun p => belt n p ∧ Q p) ≤
      count (minus n f) (beltH n f Q) := by
  have a := h (fun p => belt n p ∧ Q p)
  rw [Nat.add_zero,count_select,count_select] at a
  rw [count_select]
  refine Nat.le_trans (count_mono ?_) (Nat.le_trans a (count_mono ?_))
  · rintro p _ ⟨r,b,v⟩
    refine ⟨⟨r,?_⟩,b,v⟩
    unfold belt at b
    unfold Ledge.mid
    have z := abs_gap n p
    rw [ite_eq_left (by omega)] at z
    omega
  rintro q _ ⟨l,p,hp,v,e⟩
  obtain ⟨m,d⟩ := mem_select.mp hp
  exact ⟨l,p,mem_select.mpr ⟨m,d.1⟩,v,e⟩

theorem bound
    (outer_ok : Condition (select (requests n f) (banks n)) (minus n f) close 0)
    (ledge_ok : Condition (Ledge.asks n f) (Ledge.pays n f) close 0) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) + count (minus n f) (joint n f Q) := by
  have l := bank_bound outer_ok Q
  have r := belt_bound ledge_ok Q
  have u : count (minus n f) (bankH n f Q) + count (minus n f) (beltH n f Q) ≤
      count (minus n f) (near (requests n f) close Q) + count (minus n f) (joint n f Q) := by
    apply overlap
    · rintro q ⟨p,m,⟨_,v⟩,e⟩
      exact ⟨p,m,v,e⟩
    · rintro q ⟨_,p,m,⟨_,v⟩,e⟩
      exact ⟨p,m,v,e⟩
    · exact fun _ h1 h2 => joint_iff.mpr ⟨h1,h2⟩
  have x := count_split (requests n f) (banks n) Q
  rw [count_select,count_select (requests n f) (fun x => ¬banks n x)] at x
  have y := count_split (requests n f) (belt n) (fun p => ¬banks n p ∧ Q p)
  rw [count_select,count_select (requests n f) (fun x => ¬belt n x)] at y
  have a := count_mono (xs:=requests n f) (p:=fun p => belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => belt n p ∧ Q p) (fun _ _ h => ⟨h.1,h.2.2⟩)
  have b := count_mono (xs:=requests n f) (p:=fun p => ¬belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => core n p ∧ Q p) (by
      rintro p _ ⟨m,k,q⟩
      refine ⟨?_,q⟩
      unfold core;unfold belt at m;unfold banks at k;omega)
  omega

end GuardStrips.SquareHall.Bridge
