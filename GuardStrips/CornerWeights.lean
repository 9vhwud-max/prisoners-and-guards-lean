import GuardStrips.CornerDual

/-!
# Cell weights do not remove the obstruction

A translation-invariant linear density objective may put arbitrary
signed weights on the 25 positions of a window. Every position has
the same signed occupancy imbalance (22 over a signed mass of 36).
Consequently no such objective of positive total weight admits a
window certificate tight throughout the regular NW corner.
-/
namespace GuardStrips.CornerDual

def bitAt (i z : Nat) : Nat := z/2^i%2

theorem bit_gap (i : Nat) (hi : i < 25) :
    (P.map (bitAt i)).sum = (N.map (bitAt i)).sum + 22 := by
  have all : (List.range 25).all (fun j => decide
      ((P.map (bitAt j)).sum = (N.map (bitAt j)).sum + 22)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))

def weight (w : Nat → Int) := ((List.range 25).map w).sum

/-- Each position contributes its weight times 3 if empty, −2 if
occupied. Thus this is 3 times total weight less 5 times occupied weight. -/
def charge (w : Nat → Int) (is : List Nat) (z : Nat) :=
  (is.map fun i => (3 - 5*(bitAt i z : Int))*w i).sum

def weighted (w F G : Nat → Int) (z : Nat) :=
  charge w (List.range 25) z + F (right z) + G (bottom z) - F (left z) - G (top z)

private theorem step (w : Nat → Int) (i : Nat) (is xs : List Nat) :
    (xs.map (charge w (i::is))).sum = (xs.map (charge w is)).sum +
      (3*(xs.length : Int) - 5*((xs.map (bitAt i)).sum : Nat))*w i := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    unfold charge
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,
      Int.mul_one,Int.add_mul,Int.sub_mul]
    omega

private theorem diff (w : Nat → Int) (is : List Nat) (valid : ∀ i ∈ is, i < 25) :
    (N.map (charge w is)).sum = (P.map (charge w is)).sum + 2*(is.map w).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have e := ih (fun j hj => valid j (by simp [hj]))
    obtain ⟨a,b,_⟩ := populations
    rw [step,step,a,b,bit_gap i (valid i (by simp)),List.map_cons,List.sum_cons]
    simp only [Int.natCast_add,Int.mul_add,Int.add_mul,Int.sub_mul]
    omega

private theorem separate (w F G : Nat → Int) (xs : List Nat) :
    (xs.map (weighted w F G)).sum =
      (xs.map (charge w (List.range 25))).sum + (xs.map (slack5 0 F G)).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,weighted,slack5,residual,Int.mul_zero]
    omega

theorem weighted_identity (w F G : Nat → Int) :
    (N.map (weighted w F G)).sum = (P.map (weighted w F G)).sum + 2*weight w := by
  rw [separate,separate,diff w _ (fun _ h => List.mem_range.mp h)]
  unfold slack5 weight
  rw [signed5]
  omega

theorem weighted_peak (w F G : Nat → Int)
    (ok : ∀ z, Valid z → 0 ≤ weighted w F G z) :
    ∃ p ∈ source, 2*weight w ≤ 37*weighted w F G (nw p) := by
  apply witness
  rw [weighted_identity]
  exact Int.le_add_of_nonneg_left (nonneg _ ok)

theorem weighted_obstruction (w F G : Nat → Int) (pos : 0 < weight w)
    (ok : ∀ z, Valid z → 0 ≤ weighted w F G z) :
    ¬∀ x y, 12 ≤ x → x ≤ 24 → 12 ≤ y → y ≤ 21 → weighted w F G (nw (x,y)) = 0 := by
  intro tight
  obtain ⟨⟨x,y⟩,h,b⟩ := weighted_peak w F G ok
  obtain ⟨l,r,t,d⟩ := source_inside _ h
  rw [tight x y l r t d] at b
  omega

end GuardStrips.CornerDual
