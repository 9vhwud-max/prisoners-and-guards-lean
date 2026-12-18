import GuardStrips.CircuitCostFront

/-! # Two-way transport of local occupancy tests

In sample coordinates the NW edit is simply translated. A lower
bound on the occupation of each window inherits the legal local
test; an upper bound passing the test certifies a proposed recovery.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 1800000

def shift (c q p : Point) : Point := (q.1+p.1-c.1,q.2+p.2-c.2)

variable {n : Nat} {g v : Field} {c q r : Point}

theorem below (ok : legal n g) (nw : NW n (shift c q r))
    (room : 2≤r.1 ∧ 2≤r.2) (base : c.1≤q.1 ∧ c.2≤q.2)
    (small : ∀ t, close r t → v t.1 t.2 ≤ g (shift c q t).1 (shift c q t).2) :
    Probe.pass v r = true := by
  simp only [NW,shift] at nw
  rw [Probe.pass,List.all_eq_true]
  intro t mt
  have l := (Probe.box_iff (by omega)).mp mt
  unfold Probe.within at l
  have pop := small t (by unfold close;omega)
  simp only [shift] at pop
  let x := q.1+t.1-c.1
  let y := q.2+t.2-c.2
  have bound := ok x y (by unfold x;omega) (by unfold y;omega)
  have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
  have top := Nat.mul_le_mul (cap x) (cap y)
  have sub (i j : Nat) (hi : i≤2) (hj : j≤2) :
      v (t.1+i-1) (t.2+j-1) ≤ window g n x y i j := by
    unfold window pad x y
    rw [ite_eq_right (by omega),show q.1+t.1-c.1+i-1=q.1+(t.1+i-1)-c.1 by omega,
      show q.2+t.2-c.2+j-1=q.2+(t.2+j-1)-c.2 by omega]
    exact small (t.1+i-1,t.2+j-1) (by simp only [close];omega)
  have around_le : around (fun i j => v (t.1+i-1) (t.2+j-1)) ≤
      around (window g n x y) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact sub _ _ (by decide) (by decide)
  apply decide_eq_true
  change g x y ≥ v t.1 t.2 at pop
  omega

theorem above (hn : 20 ≤ n) (ok : legal n g) (nw : NW n (shift c q r))
    (room : 2≤r.1 ∧ 2≤r.2) (base : c.1≤q.1 ∧ c.2≤q.2)
    {D : Point → Prop} (h : Probe.pass v r = true)
    (large : ∀ t, close r t →
      undo n g D (fun y => y=shift c q r) (shift c q t).1 (shift c q t).2 ≤ v t.1 t.2) :
    legal n (undo n g D (fun y => y=shift c q r)) := by
  apply Classical.byContradiction
  intro bad
  let u := undo n g D (fun y => y=shift c q r)
  obtain ⟨z,crowd⟩ := failure ok bad
  obtain ⟨_,_,p,_,_,eq,_,_,s⟩ := influence hn ok crowd
  change p=shift c q r at eq
  subst p
  simp only [NW,sees,shift] at s nw
  let t : Point := (z.1+c.1-q.1,z.2+c.2-q.2)
  have after : shift c q t=z := by simp only [shift,t,Prod.ext_iff];omega
  have m : t ∈ Probe.box r 1 := (Probe.box_iff (by omega)).mpr (by
    simp only [Probe.within,t];omega)
  rw [Probe.pass,List.all_eq_true] at h
  have law := of_decide_eq_true (h t m)
  have pop := large t (by simp only [close,t];omega)
  rw [after] at pop
  change u z.1 z.2 ≤ v t.1 t.2 at pop
  have sub (i j : Nat) (hi : i≤2) (hj : j≤2) :
      window u n z.1 z.2 i j ≤ v (t.1+i-1) (t.2+j-1) := by
    have a := large (t.1+i-1,t.2+j-1) (by simp only [close,t];omega)
    simp only [shift,t] at a
    unfold window pad
    rw [ite_eq_right (by omega)]
    change u (z.1+i-1) (z.2+j-1) ≤ _
    rw [show q.1+(z.1+c.1-q.1+i-1)-c.1=z.1+i-1 by omega,
      show q.2+(z.2+c.2-q.2+j-1)-c.2=z.2+j-1 by omega] at a
    exact a
  have le : around (window u n z.1 z.2) ≤
      around (fun i j => v (t.1+i-1) (t.2+j-1)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact sub _ _ (by decide) (by decide)
  change full n u z at crowd
  obtain ⟨_,one,high⟩ := crowd
  have cap (x : Nat) (l : 1≤x) (b : x+1<n) : span n x = 3 := by
    simp [span,show x≠0 by omega,b]
  rw [cap z.1 (by omega) (by omega),cap z.2 (by omega) (by omega)] at high
  omega

end GuardStrips.SquareHall.RigidCut.Cost.Twin
