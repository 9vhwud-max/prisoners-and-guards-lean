import GuardStrips.WingTable

/-! # One-sided transport with inequality rather than equality

The destination on a halo is allowed to have fewer occupants. Each
deleted source occupant that is absent at destination costs nothing.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal Hall
set_option maxHeartbeats 1500000

def wing (b : Bool) (d : Int) := if b then 6 ≤ d else d ≤ 0

def usable (b : Bool) (n : Nat) (p : Point) :=
  regular n p ∧ wing b (delta n p) ∧ subHalo b (pack n p)

def ox (b : Bool) : Nat := if b then 20 else 0
def oy (b : Bool) : Nat := if b then 0 else 20

def carry (b : Bool) (n : Nat) (p : Point) :=
  ((pack n p).1 + ox b, (pack n p).2 + oy b)

variable {n : Nat} {p q : Point} {f : Field} {b : Bool}

theorem carry_eq (m : p ∈ cells n) (b : Bool) :
    carry b n p = (level n p.1 + (offset n p + ox b),level n p.2 + (offset n p + oy b)) := by
  rw [carry,pack_eq m]
  simp only [Nat.add_assoc]

theorem carry_inj (hn : 20 ≤ n) (b : Bool) (p q : Point) (e : carry b n p = carry b n q) :
    p=q := by
  simp only [carry,Prod.mk.injEq,Nat.add_right_cancel_iff] at e
  exact pack_inj hn _ _ (Prod.ext e.1 e.2)

theorem carry_NW (m : p ∈ cells n) (b : Bool) : NW (order n) (carry b n p) := by
  have a := pack_NW m
  unfold NW at a
  cases b <;> simp only [carry,ox,oy,ite_true,Bool.false_eq_true,ite_false,NW,order] <;> omega

theorem carry_mem (m : p ∈ cells n) (b : Bool) : carry b n p ∈ cells (order n) := by
  have h := carry_NW m b
  unfold NW at h
  rw [cells_mem]
  omega

theorem carry_far (m : p ∈ cells n) (u : wing b (delta n p)) :
    18 ≤ gap (order n) (carry b n p) := by
  have eq : carry b n p = send n p := by
    rw [delta_eq m] at u
    cases b <;> simp only [wing,ite_true,Bool.false_eq_true,ite_false] at u <;>
      simp only [carry,ox,oy,send,push,ite_true,Bool.false_eq_true,ite_false] <;>
      split <;> simp <;> omega
  rw [eq]
  exact Nat.le_trans (by decide) (send_far m).2

theorem carry_value (m : q ∈ cells n) (u : usable b n p) (c : close p q) :
    reference (order n) (carry b n q).1 (carry b n q).2 = stripe b (pack n q) := by
  have hi := carry_NW m b
  unfold NW at hi
  rw [nw_reference (by omega) (by omega)]
  have d := delta_step (n:=n) c
  have a := u.2.1
  rw [delta_eq m] at d
  cases b <;> simp only [wing,ite_true,Bool.false_eq_true,ite_false] at a <;>
    simp only [carry,ox,oy,stripe,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
  · rw [left_stripe _ _ (by omega)]
    unfold Diagonal.stripe
    rw [show (1+((pack n q).2+20))%2=(1+(pack n q).2)%2 by omega]
  · rw [right_stripe _ _ (by omega)]
    unfold Diagonal.stripe
    rw [show (1+((pack n q).1+20))%2=(1+(pack n q).1)%2 by omega]

theorem carry_le (m : p ∈ cells n) (e : q ∈ cells n) (u : usable b n p) (c : close p q) :
    reference (order n) (carry b n q).1 (carry b n q).2 ≤ reference n q.1 q.2 := by
  rw [carry_value e u c,← packed_value e (safe_of_near u.1 c)]
  exact (halo_iff m u.1 (subAt b)).mpr u.2.2 q e c

noncomputable def replica (b : Bool) (n : Nat) (f : Field) :=
  plant n f (reference n) (reference (order n)) (carry b n)

private theorem image_le (hn : 20 ≤ n) (m : q ∈ cells n)
    (le : reference (order n) (carry b n q).1 (carry b n q).2 ≤ reference n q.1 q.2) :
    replica b n f (carry b n q).1 (carry b n q).2 ≤ f q.1 q.2 := by
  simp only [replica,plant,Prod.eta]
  split
  · rename_i hit
    obtain ⟨w,u,e⟩ := List.mem_map.mp hit
    rw [carry_inj hn b w q e] at u
    exact Nat.le_of_eq (extras_mem.mp u).2.2.1.symm
  split
  · omega
  rename_i off
  obtain ⟨x,y⟩ := cells_mem.mp m
  have := bit (BandRepair.repaired_legal n hn) x y
  by_cases e : reference n q.1 q.2 = 1 ∧ f q.1 q.2 = 0
  · exact False.elim (off (List.mem_map.mpr ⟨q,holes_mem.mpr ⟨x,y,e⟩,rfl⟩))
  unfold reference at *
  omega

theorem replica_legal (hn : 20 ≤ n) (ok : legal n f)
    (add : ∀ p ∈ plus n f, usable b n p) :
    legal (order n) (replica b n f) := by
  intro x y hx hy
  by_cases hit : ∃ p ∈ plus n f, x ≤ (carry b n p).1+1 ∧ (carry b n p).1 ≤ x+1 ∧
      y ≤ (carry b n p).2+1 ∧ (carry b n p).2 ≤ y+1
  · obtain ⟨p,hp,near⟩ := hit
    have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl hp))
    have loc := carry_NW h b
    unfold NW at loc
    have x' : 0<x ∧ x+1<order n := by omega
    have y' : 0<y ∧ y+1<order n := by omega
    rw [carry_eq h] at near
    have g := add p hp
    obtain ⟨a,l,r,A⟩ := position g.1.1 near.1 near.2.1
    obtain ⟨z,u,d,B⟩ := position g.1.2 near.2.2.1 near.2.2.2
    apply dominated ok hx hy (a:=a) (b:=z) (by omega) (by omega) _ (high n p.1) (high n p.2)
    · intro i j hi hj
      obtain ⟨l1,l2,_,l4⟩ := A i hi
      obtain ⟨u1,u2,_,u4⟩ := B j hj
      let q : Point := (a+rev (high n p.1) i-1,z+rev (high n p.2) j-1)
      have small (w : Bool) {k : Nat} (hk : k≤2) : rev w k ≤ 2 := by unfold rev; split <;> omega
      have i2 := small (high n p.1) hi
      have j2 := small (high n p.2) hj
      have m : q ∈ cells n := cells_mem.mpr ⟨by unfold q; simp only; omega,
        by unfold q; simp only; omega⟩
      have edge : close p q := ⟨l2,l1,u2,u1⟩
      have e := image_le (f:=f) hn m (carry_le h m g edge)
      rw [carry_eq m,same_offset g.1 edge] at e
      unfold q at e
      simp only [l4,u4] at e
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact e
    · simp [span,show a≠0 by omega,show z≠0 by omega,show x≠0 by omega,
        show y≠0 by omega,r,d,x'.2,y'.2]
  · have base : legal (order n) (reference (order n)) :=
      BandRepair.repaired_legal _ (by unfold order side;omega)
    apply dominated base hx hy hx hy (Nat.le_refl _) false false
    intro i j hi hj
    simp only [window,pad,rev,Bool.false_eq_true,ite_false]
    split
    · exact Nat.le_refl _
    unfold replica plant
    split
    · rename_i inList
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp inList
      exact False.elim (hit ⟨p,hp,by rw [eq]; simp only; omega⟩)
    split <;> omega

end GuardStrips.SquareHall.Wing
