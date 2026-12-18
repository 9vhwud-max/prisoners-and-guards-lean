import GuardStrips.ExtensionCross

/-! Exact seam count for the joined extension. The gain of two sites
for even sides removes the parity term from the square estimate. -/

namespace GuardStrips.Extension
open Rings
variable {n : Nat} {f : Field}

private theorem mass_add (n : Nat) (g h : Nat → Nat) :
    Rigid.sum n (fun i => g i + h i) = Rigid.sum n g + Rigid.sum n h := by
  unfold Rigid.sum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    simp only [List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
    omega

private theorem mass_mul (n c : Nat) (g : Nat → Nat) :
    Rigid.sum n (fun i => g i * c) = Rigid.sum n g * c := by
  unfold Rigid.sum
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,Nat.add_mul]

private theorem mass_mul' (n c : Nat) (g : Nat → Nat) :
    Rigid.sum n (fun i => c * g i) = c * Rigid.sum n g := by
  rw [Nat.mul_comm c, ← mass_mul]
  simp only [Nat.mul_comm c]

theorem cap_count (n : Nat) (a : Bool) : Rigid.sum (n+2) (cap n a) =
    if a then 1 else 2 := by
  have inner (m : Nat) (hm : m ≤ n) : Rigid.sum m (fun i => cap n a (i+1)) = 0 := by
    unfold Rigid.sum
    induction m with
    | zero => rfl
    | succ m ih =>
      simp [List.range_succ,ih (by omega),cap_old (show m < n by omega)]
  have ends : Rigid.sum (n+2) (cap n a) =
      cap n a 0 + Rigid.sum n (fun i => cap n a (i+1)) + cap n a (n+1) := by
    unfold Rigid.sum
    rw [List.range_succ, List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_assoc]
  rw [ends,inner n (by omega)]
  cases a <;> simp [cap,gap,core,idx,tip,Nat.mod_eq_of_lt (show n+1 < n+2 by omega)]

theorem joined_count (hf : legal n f) (a : Bool) :
    Rigid.total (n+2) (n+2) (joined n f a) = total n f + 4*((n+1)/2) + 2 := by
  rw [← extend_count hf]
  unfold Rigid.total joined
  simp only [mass_add,mass_mul,mass_mul',cap_count]
  cases a <;> rfl

theorem joined_bound (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f) :
    5*(total n f + 4*((n+1)/2) + 2) ≤ 3*((n+2)*(n+2)) := by
  obtain ⟨a,ha⟩ := choose_corner hn hf
  rw [← joined_count hf a]
  exact Rigid.density_upper (joined_binary hf a) (joined_law hn he hf ha)
    (joined_px n f a) (joined_py n f a)

/-- The sharper, parity-free upper bound for every legal square. -/
theorem legal_upper (hn : 2 ≤ n) (hf : legal n f) :
    5 * total n f ≤ 3*n^2 + 2*n + 2 := by
  rw [Nat.pow_two]
  by_cases he : n%2 = 0
  · have h := joined_bound hn he hf
    rw [Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at h
    omega
  · have h := extension_bound hn hf
    rw [Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at h
    omega

/-- The two-site gain at even side lengths makes the constant uniform. -/
theorem square_upper_uniform (n : Nat) (hn : 2 ≤ n) :
    5 * Digits.square n ≤ 3*n^2 + 2*n + 2 := by
  obtain ⟨f,hf,eq⟩ := (exact_square n (by omega)).2
  rw [← eq]
  exact legal_upper hn hf

end GuardStrips.Extension
