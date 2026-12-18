import GuardStrips.WingMap

/-! # Comparing a supported edit with an off-diagonal copy

The test at an added site only needs coincidence with the reference
and a constant direction of translation on its distance-two halo.
No agreement is assumed between the two edited fields away from it.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Hall Normal
set_option maxHeartbeats 1500000

def agrees (n : Nat) (q : Point) :=
  reference (order n) (send n q).1 (send n q).2 = reference n q.1 q.2

def movable (n : Nat) (p : Point) :=
  regular n p ∧ ∀ q ∈ cells n, close p q →
    agrees n q ∧ (delta n p ≤ 0 ↔ delta n q ≤ 0)

variable {n : Nat} {f : Field} {p q : Point}

theorem outer_movable (a : regular n p) (d : outer n p) : movable n p := by
  refine ⟨a,?_⟩
  intro q h c
  obtain ⟨z,side⟩ := pure_near d c
  exact ⟨send_agrees h (safe_of_near a c) z,side⟩

noncomputable def moved (n : Nat) (f : Field) :=
  plant n f (reference n) (reference (order n)) (send n)

theorem moved_legal (hn : 20 ≤ n) (ok : legal n f) (add : ∀ p ∈ plus n f, movable n p) :
    legal (order n) (moved n f) := by
  intro x y hx hy
  by_cases hit : ∃ p ∈ plus n f, x ≤ (send n p).1+1 ∧ (send n p).1 ≤ x+1 ∧
      y ≤ (send n p).2+1 ∧ (send n p).2 ≤ y+1
  · obtain ⟨p,hp,near⟩ := hit
    have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl hp))
    have loc := (send_far h).1
    unfold NW at loc
    have x' : 0<x ∧ x+1<order n := by omega
    have y' : 0<y ∧ y+1<order n := by omega
    rw [send_eq h] at near
    have g := add p hp
    obtain ⟨a,l,r,A⟩ := position g.1.1 near.1 near.2.1
    obtain ⟨b,u,d,B⟩ := position g.1.2 near.2.2.1 near.2.2.2
    apply dominated ok hx hy (a:=a) (b:=b) (by omega) (by omega) _ (high n p.1) (high n p.2)
    · intro i j hi hj
      obtain ⟨l1,l2,l3,l4⟩ := A i hi
      obtain ⟨u1,u2,u3,u4⟩ := B j hj
      let q : Point := (a+rev (high n p.1) i-1,b+rev (high n p.2) j-1)
      have small (w : Bool) {k : Nat} (hk : k≤2) : rev w k ≤ 2 := by unfold rev; split <;> omega
      have i2 := small (high n p.1) hi
      have j2 := small (high n p.2) hj
      have m : q ∈ cells n := cells_mem.mpr ⟨by unfold q; simp only; omega,
        by unfold q; simp only; omega⟩
      have edge : close p q := ⟨l2,l1,u2,u1⟩
      obtain ⟨same,dir⟩ := g.2 q m edge
      have e := plant_image ok (BandRepair.repaired_legal n hn) (send_inj hn) m same
      have shift : offset n q = offset n p := by
        unfold offset q
        simp only [l3,u3]
      have sx : dx n q = dx n p := by simp only [dx,shift,dir]
      have sy : dy n q = dy n p := by simp only [dy,shift,dir]
      rw [send_eq m,sx,sy] at e
      change moved n f (level n q.1+dx n p) (level n q.2+dy n p) = f q.1 q.2 at e
      unfold q at e
      simp only [l4,u4] at e
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact Nat.le_of_eq e
    · simp [span,show a≠0 by omega,show b≠0 by omega,show x≠0 by omega,
        show y≠0 by omega,r,d,x'.2,y'.2]
  · have base : legal (order n) (reference (order n)) :=
      BandRepair.repaired_legal _ (by unfold order side;omega)
    apply dominated base hx hy hx hy (Nat.le_refl _) false false
    intro i j hi hj
    simp only [window,pad,rev,Bool.false_eq_true,ite_false]
    split
    · exact Nat.le_refl _
    unfold moved plant
    split
    · rename_i inList
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp inList
      exact False.elim (hit ⟨p,hp,by rw [eq]; simp only; omega⟩)
    split <;> omega

theorem off_center (hn : 20 ≤ n) (ok : legal n f)
    (off : ∀ p ∈ plus n f, 18 ≤ gap n p) : total n f ≤ total n (reference n) := by
  obtain ⟨J,g⟩ := bulk_exists hn ok
  have c : count (plus n f) (fun _ => True) ≤ count (minus n f) (fun _ => True) :=
    inject_count (extras_nodup _ _ _) J
      (fun p hp _ => ⟨(g.valid p hp (off p hp)).1,trivial⟩)
      (fun p hp _ q hq _ => g.inj p hp (off p hp) q hq (off q hq))
  rw [count_true,count_true] at c
  have e : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance ok (BandRepair.repaired_legal n hn)
  omega

theorem no_gain (hn : 20 ≤ n) (ok : legal n f)
    (add : ∀ p ∈ plus n f, movable n p)
    (same : ∀ q ∈ changeSet n f (reference n), agrees n q) :
    total n f ≤ total n (reference n) := by
  have sz : 20 ≤ order n := by unfold order side; omega
  have upper : total (order n) (moved n f) ≤ total (order n) (reference (order n)) := by
    apply off_center sz (moved_legal hn ok add)
    intro p hp
    obtain ⟨_,_,a,b⟩ := extras_mem.mp hp
    unfold moved plant at a
    split at a
    · rename_i e
      obtain ⟨q,hq,t⟩ := List.mem_map.mp e
      have h : q ∈ cells n := change_mem (List.mem_append.mpr (.inl hq))
      have g := (send_far h).2
      rw [t] at g
      exact Nat.le_trans (by decide : 18 ≤ 20) g
    split at a <;> omega
  have cnt : total (order n) (moved n f) + total n (reference n) =
      total (order n) (reference (order n)) + total n f :=
    plant_count ok (BandRepair.repaired_legal n hn) (BandRepair.repaired_legal _ sz)
      (send_inj hn) (fun q hq => ⟨send_mem (change_mem hq),same q hq⟩)
  omega

end GuardStrips.SquareHall.Wing
