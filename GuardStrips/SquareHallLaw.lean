import GuardStrips.SquareHallModel
import GuardStrips.HallModel

/-! Exchange in the actual square. Each clipped neighbourhood of the
result is a subset of the corresponding neighbourhood of one parent.
No assumption of degree eight, periodicity, or a margin is made. -/
namespace GuardStrips.SquareHall
open Rings Hall
set_option maxHeartbeats 1000000

def Strict (n : Nat) (f g : Field) : Prop :=
  ∀ u : Point → Prop, 0 < count (holes n f g) u →
    count (holes n f g) u < count (extras n f g) (near (holes n f g) close u)

def Closest (n : Nat) (f g : Field) : Prop :=
  ∀ h : Field, legal n h → total n h = total n f →
    (extras n f g).length ≤ (extras n h g).length

open Classical in
/-- Fill the selected holes and delete precisely their neighbouring extras. -/
noncomputable def splice (n : Nat) (f g : Field) (u : Point → Prop) : Field := fun x y =>
  if (x,y) ∈ holes n f g ∧ u (x,y) then 1
  else if (x,y) ∈ extras n f g ∧ near (holes n f g) close u (x,y) then 0
  else f x y

variable {n : Nat} {f g : Field} {u : Point → Prop}

theorem bit (ok : legal n f) {x y : Nat} (hx : x < n) (hy : y < n) : f x y ≤ 1 :=
  (ok x y hx hy).elim (fun h => by omega) (fun h => by omega)

private theorem inherit_at {b : Field} {x y : Nat} (hx : x < n) (hy : y < n)
    (ok : legal n f) (le : ∀ i j, i ≤ 2 → j ≤ 2 → window b n x y i j ≤ window f n x y i j) :
    b x y = 0 ∨ (b x y = 1 ∧ 2 * around (window b n x y) ≤ span n x * span n y - 1) := by
  have mid := le 1 1 (by decide) (by decide)
  unfold window pad at mid
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at mid
  have e : b x y ≤ f x y := mid
  have a : around (window b n x y) ≤ around (window f n x y) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have := ok x y hx hy
  omega

private theorem dominated (ok : legal n f) (u : Point → Prop) (x y : Nat) :
    (∀ i j, i ≤ 2 → j ≤ 2 → window (splice n f g u) n x y i j ≤ window f n x y i j) ∨
    (∀ i j, i ≤ 2 → j ≤ 2 → window (splice n f g u) n x y i j ≤ window g n x y i j) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no i j hi hj
  apply Nat.le_of_not_gt
  intro rise
  unfold window pad at rise
  split at rise
  · omega
  rename_i h
  let q := (x+i-1,y+j-1)
  have b := bit ok (x:=q.1) (y:=q.2) (by unfold q; simp; omega) (by unfold q; simp; omega)
  have ex : q ∈ extras n f g ∧ ¬ near (holes n f g) close u q := by
    change g q.1 q.2 < splice n f g u q.1 q.2 at rise
    have qs : q.1 < n ∧ q.2 < n := by unfold q; simp; omega
    unfold splice at rise
    split at rise
    · rename_i add
      have : g q.1 q.2 = 1 := (holes_mem.mp add.1).2.2.1
      omega
    split at rise
    · omega
    rename_i absent
    have e : q ∈ extras n f g := extras_mem.mpr ⟨qs.1,qs.2,by omega,by omega⟩
    exact ⟨e,fun near' => absent ⟨e,near'⟩⟩
  apply no
  intro a b' ha hb
  unfold window pad
  split
  · exact Nat.le_refl _
  unfold splice
  split
  · rename_i add
    exact False.elim (ex.2 ⟨_,add.1,add.2,by unfold close q; simp; omega⟩)
  split <;> omega

theorem splice_legal (ok : legal n f) (refok : legal n g) (u : Point → Prop) :
    legal n (splice n f g u) := by
  intro x y hx hy
  exact (dominated ok u x y).elim (inherit_at hx hy ok) (inherit_at hx hy refok)

theorem balance (ok : legal n f) (refok : legal n g) :
    total n f + (holes n f g).length = total n g + (extras n f g).length := by
  rw [total_cells,total_cells]
  unfold holes extras
  have all : ∀ p ∈ cells n, p.1 < n ∧ p.2 < n := fun _ hp => cells_mem.mp hp
  generalize cells n = l at *
  induction l with
  | nil => rfl
  | cons p l ih =>
    have s := all p (by simp)
    have a := bit ok s.1 s.2
    have b := bit refok s.1 s.2
    have e := ih (by intro i hi; exact all i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

end GuardStrips.SquareHall
