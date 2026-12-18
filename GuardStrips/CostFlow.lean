import GuardStrips.CornerWeights

/-! # Weighted window obstructions of variable dimensions

Bits run from left to right in each row, with the first row least
significant. The signed lists may contain repetitions. The finite
checks use ordinary integer overlap keys, not numerical LP values. -/
namespace GuardStrips.Pressure.Flow
open CornerDual
set_option maxHeartbeats 2000000

def crop (stride w h z : Nat) : Nat :=
  ((List.range h).map fun y => z / 2^(stride*y) % 2^w * 2^(w*y)).sum

def west (w h z : Nat) := crop w (w-1) h z
def east (w h z : Nat) := west w h (z/2)
def north (w h z : Nat) := z % 2^(w*(h-1))
def south (w z : Nat) := z / 2^w

def patch (w h : Nat) (p : Nat × Nat) :=
  ((List.range (w*h)).map fun i =>
    SquareHall.reference 128 (p.1+i%w) (p.2+i/w) * 2^i).sum

def hood (w h i : Nat) :=
  (List.range (w*h)).filter fun j =>
    decide (i%w ≤ j%w+1 ∧ j%w ≤ i%w+1 ∧ i/w ≤ j/w+1 ∧ j/w ≤ i/w+1)

/-- A fragment uses degree-four clipping even on its cut edges. -/
def fits (w h z : Nat) : Bool :=
  decide (z < 2^(w*h)) && (List.range (w*h)).all fun i =>
    bitAt i z == 0 || decide (((hood w h i).map fun j => bitAt j z).sum ≤ 5)

def Check (w h a b : Nat) (P : List Nat) (Q : List (Nat × Nat)) : Bool :=
  let N := Q.map (patch w h)
  decide (P.length = N.length + a) &&
  P.all (fits w h) &&
  ((P.map (west w h) ++ N.map (east w h)).mergeSort ==
    (P.map (east w h) ++ N.map (west w h)).mergeSort) &&
  ((P.map (north w h) ++ N.map (south w)).mergeSort ==
    (P.map (south w) ++ N.map (north w h)).mergeSort) &&
  (List.range (w*h)).all (fun i =>
    decide ((P.map (bitAt i)).sum = (N.map (bitAt i)).sum + b))

def energy (w h : Nat) (v F G : Nat → Int) (z : Nat) :=
  charge v (List.range (w*h)) z +
    F (east w h z) + G (south w z) - F (west w h z) - G (north w h z)

variable {w h a b : Nat} {P N : List Nat} {Q : List (Nat × Nat)}

private theorem perm_sum (xs ys : List Nat) (f : Nat → Int)
    (eq : xs.mergeSort = ys.mergeSort) : (xs.map f).sum = (ys.map f).sum := by
  have l := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
  rw [eq] at l
  have e := (l.symm.trans (List.mergeSort_perm ys _)).map f
  have u {p q : List Int} (k : p.Perm q) : p.sum = q.sum := by
    induction k with
    | nil => rfl
    | cons x _ ih => simp only [List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  exact u e

private theorem formula (w h : Nat) (v F G : Nat → Int) (xs : List Nat) :
    (xs.map (energy w h v F G)).sum =
      (xs.map (charge v (List.range (w*h)))).sum +
      ((xs.map (east w h)).map F).sum + ((xs.map (south w)).map G).sum -
      ((xs.map (west w h)).map F).sum - ((xs.map (north w h)).map G).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold energy
    omega

private theorem step (v : Nat → Int) (i : Nat) (is xs : List Nat) :
    (xs.map (charge v (i::is))).sum = (xs.map (charge v is)).sum +
      (3*(xs.length : Int) - 5*((xs.map (bitAt i)).sum : Nat))*v i := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    unfold charge
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,
      Int.mul_one,Int.add_mul,Int.sub_mul]
    omega

private theorem diff (v : Nat → Int) (is : List Nat) (mass : P.length = N.length+a)
    (gap : ∀ i ∈ is, (P.map (bitAt i)).sum = (N.map (bitAt i)).sum + b) :
    (N.map (charge v is)).sum =
      (P.map (charge v is)).sum + (5*(b : Int)-3*a)*(is.map v).sum := by
  induction is with
  | nil =>
    have zero (xs : List Nat) : (xs.map (charge v [])).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons,List.sum_cons,ih];rfl
    rw [zero,zero]
    simp
  | cons i is ih =>
    have e := ih (fun j hj => gap j (by simp [hj]))
    rw [step,step,mass,gap i (by simp),List.map_cons,List.sum_cons]
    simp only [Int.natCast_add,Int.mul_add,Int.add_mul,Int.sub_mul]
    simp only [Int.sub_mul] at e
    omega

theorem identity (t : Check w h a b P Q = true) (v F G : Nat → Int) :
    ((Q.map (patch w h)).map (energy w h v F G)).sum =
      (P.map (energy w h v F G)).sum + (5*(b : Int)-3*a)*((List.range (w*h)).map v).sum := by
  simp only [Check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at t
  obtain ⟨⟨⟨⟨len, _⟩,across⟩,down⟩,bits⟩ := t
  have h1 := perm_sum _ _ F across
  have h2 := perm_sum _ _ G down
  simp only [List.map_append,List.sum_append] at h1 h2
  rw [formula,formula,diff v _ len bits]
  omega

theorem total_gap (t : Check w h a b P Q = true) (v F G : Nat → Int)
    (ok : ∀ z, fits w h z = true → 0 ≤ energy w h v F G z) :
    (5*(b : Int)-3*a)*((List.range (w*h)).map v).sum ≤
      ((Q.map (patch w h)).map (energy w h v F G)).sum := by
  have e := identity t v F G
  simp only [Check,Bool.and_eq_true,List.all_eq_true] at t
  have all := t.1.1.1.2
  let r := energy w h v F G
  have yes (xs : List Nat) (s : xs ⊆ P) : 0 ≤ (xs.map r).sum := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (ok x (all _ (s (by simp))))
        (ih (fun _ m => s (List.mem_cons_of_mem _ m)))
  rw [e]
  exact Int.le_add_of_nonneg_left (yes P (fun _ m => m))

theorem peak (t : Check w h a b P Q = true) (len : 0 < Q.length)
    (v F G : Nat → Int) (ok : ∀ z, fits w h z = true → 0 ≤ energy w h v F G z) :
    ∃ p ∈ Q, (5*(b : Int)-3*a)*((List.range (w*h)).map v).sum ≤
      (Q.length : Int)*energy w h v F G (patch w h p) := by
  let r := energy w h v F G
  let K := (5*(b : Int)-3*a)*((List.range (w*h)).map v).sum
  have lower : K ≤ ((Q.map (patch w h)).map r).sum := total_gap t v F G ok
  apply Classical.byContradiction
  intro bad
  have upper (qs : List (Nat × Nat)) (sub : qs ⊆ Q) :
      (Q.length : Int)*((qs.map (patch w h)).map r).sum ≤ (qs.length : Int)*(K-1) := by
    induction qs with
    | nil => simp
    | cons p xs ih =>
      have hi : ¬ K ≤ (Q.length : Int)*r (patch w h p) :=
        fun h => bad ⟨p,sub (by simp),h⟩
      have h := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
        Int.natCast_one,Int.mul_add,Int.add_mul,Int.one_mul]
      omega
  have contradiction := Int.mul_lt_mul_of_pos_left
    (show K-1 < ((Q.map (patch w h)).map r).sum by omega)
    (show (0:Int) < Q.length by omega)
  exact (Int.not_le.mpr contradiction) (upper Q (fun _ m => m))

theorem obstruction (t : Check w h a b P Q = true) (len : 0 < Q.length) (gap : 3*a<5*b)
    (v F G : Nat → Int) (pos : 0 < ((List.range (w*h)).map v).sum)
    (ok : ∀ z, fits w h z = true → 0 ≤ energy w h v F G z) :
    ∃ p ∈ Q, 0 < energy w h v F G (patch w h p) := by
  obtain ⟨p,m,e⟩ := peak t len v F G ok
  have d : 0 < (5*(b : Int)-3*a)*((List.range (w*h)).map v).sum :=
    Int.mul_pos (by omega) pos
  refine ⟨p,m,Int.lt_of_not_ge ?_⟩
  intro le
  have u := Int.mul_le_mul_of_nonneg_left le (show (0:Int) ≤ Q.length by omega)
  rw [Int.mul_zero] at u
  omega

end GuardStrips.Pressure.Flow
