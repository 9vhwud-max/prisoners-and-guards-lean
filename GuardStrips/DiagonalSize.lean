import GuardStrips.DiagonalGap
import GuardStrips.HallModel

/-! A width-w diagonal strip has at most two intervals of length
2w+1 in each row. Clipping and overlaps can only reduce the count. -/
namespace GuardStrips.SquareHall
open Hall
set_option maxHeartbeats 1500000

private theorem append_count (l r : List Point) (p : Point → Prop) :
    count (l ++ r) p = count l p + count r p := by
  simp [count,select]

private def width (z w i : Nat) : Nat := min i (z+w+1) - (z-w)

private theorem width_mono (z w i : Nat) :
    width z w i ≤ width z w (i+1) := by unfold width; omega

private theorem width_rise {z w i : Nat} (a : i ≤ z+w) (b : z ≤ i+w) :
    width z w i + 1 ≤ width z w (i+1) := by unfold width; omega

private theorem row_bound (n w y i : Nat) (hi : i ≤ n) :
    let z := min y (n-1-y)
    count ((List.range i).map fun x => (x,y)) (fun p => gap n p ≤ w) ≤
      width z w i + width (n-1-z) w i := by
  let z := min y (n-1-y)
  induction i with
  | zero => simp
  | succ i ih =>
    have small := ih (by omega)
    dsimp only at small ⊢
    rw [show min y (n-1-y) = z from rfl] at small ⊢
    rw [List.range_succ,List.map_append,append_count,List.map_singleton,count_cons,count_nil]
    have a := width_mono z w i
    have b := width_mono (n-1-z) w i
    split
    · rename_i h
      change (min i (n-1-i)-z) + (z-min i (n-1-i)) ≤ w at h
      by_cases l : i ≤ n-1-i
      · have c : width z w i + 1 ≤ width z w (i+1) := width_rise (by omega) (by omega)
        omega
      · have hz : z ≤ n-1 := by unfold z; omega
        have c : width (n-1-z) w i + 1 ≤ width (n-1-z) w (i+1) :=
          width_rise (by omega) (by omega)
        omega
    · omega

theorem strip_size (n w : Nat) :
    count (cells n) (fun p => gap n p ≤ w) ≤ (4*w+2)*n := by
  have one (y : Nat) :
      count ((List.range n).map fun x => (x,y)) (fun p => gap n p ≤ w) ≤ 4*w+2 := by
    have h := row_bound n w y n (Nat.le_refl _)
    dsimp only [width] at h
    omega
  have rows (ys : List Nat) :
      count (ys.flatMap fun y => (List.range n).map fun x => (x,y)) (fun p => gap n p ≤ w)
        ≤ (4*w+2)*ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons,append_count,List.length_cons,Nat.mul_succ,Nat.add_comm _ (4*w+2)]
      exact Nat.add_le_add (one y) ih
  simpa only [cells,List.length_range] using rows (List.range n)

end GuardStrips.SquareHall
