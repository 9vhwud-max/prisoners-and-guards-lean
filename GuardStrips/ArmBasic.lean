import GuardStrips.ArmModel

namespace GuardStrips.Arms
open Rings Band

theorem distance_zero (n : Nat) (f : Field) (p : Plan)
    (matchAll : ∀ v h t x, t < 5*blocks n → t+5 ≤ x → x+t+5 < n →
      actual n f v h t x = target p v h t x) : distance n f p = 0 := by
  have line0 (v h : Bool) (t : Nat) (ht : t < 5*blocks n) :
      line n (diff n f p) v h t = 0 := by
    unfold line
    have aux (l : List Nat) (hl : ∀ i ∈ l, i < n-2*t-10) :
        (l.map fun i => diff n f p v h t (t+5+i)).sum = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        have hi := hl i (by simp)
        have eq := matchAll v h t (t+5+i) ht (by omega) (by omega)
        rw [List.map_cons,List.sum_cons,ih (by intro k hk; exact hl k (by simp [hk]))]
        simp [diff,eq]
    exact aux _ (fun _ hi => List.mem_range.mp hi)
  have l0 (t : Nat) (ht : t < 5*blocks n) : layer n (diff n f p) t = 0 := by
    simp [layer,line0 _ _ t ht]
  have all0 (j k : Nat) (hk : j+5*k ≤ 5*blocks n) :
      fold n (diff n f p) j k = 0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [fold,ih (j+5) (by omega),block,l0 j (by omega),l0 (j+1) (by omega),
        l0 (j+2) (by omega),l0 (j+3) (by omega),l0 (j+4) (by omega)]
  exact all0 0 _ (by omega)

theorem straight_of (n : Nat) (f : Field) (p : Plan)
    (matchAll : ∀ v h t x, t < 5*blocks n → t+5 ≤ x → x+t+5 < n →
      actual n f v h t x = target p v h t x) : straight n f :=
  ⟨p,distance_zero n f p matchAll⟩

end GuardStrips.Arms
