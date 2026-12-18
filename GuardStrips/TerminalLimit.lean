import GuardStrips.TerminalReach
import GuardStrips.ExtensionStrict

/-! The two reachable checkerboard terminals lose one tenth of the area
up to a linear term, and their populations divided by the square optimum
tend to 5/6. All estimates are uniform in the colour. -/

namespace GuardStrips.Terminal
open Rings

theorem checker_complement (n a : Nat) :
    total n (checker a) + total n (checker (a+1)) = n^2 := by
  let S := fun g : Nat → Nat => ((List.range n).map g).sum
  have add (g h : Nat → Nat) : S (fun i => g i + h i) = S g + S h := by
    unfold S
    induction List.range n with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      omega
  have constant (r : Nat) : S (fun _ => r) = n*r := by
    unfold S
    clear add S
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,Nat.succ_mul]
  have both (y : Nat) : S (fun x => checker a x y) + S (fun x => checker (a+1) x y) = n := by
    rw [← add]
    have e : (fun x => checker a x y + checker (a+1) x y) = (fun _ => 1) := by
      funext x
      unfold checker
      omega
    rw [e,constant,Nat.mul_one]
  change S (fun y => S (fun x => checker a x y)) + S (fun y => S (fun x => checker (a+1) x y)) = _
  rw [← add]
  simp only [both,constant,Nat.pow_two]

theorem checker_half (n a : Nat) :
    n^2 ≤ 2*total n (checker a)+1 ∧ 2*total n (checker a) ≤ n^2+1 := by
  have h := checker_complement n a
  have b (c : Nat) : 2*total n (checker c) ≤ n^2+1 := by
    rw [Nat.pow_two]
    exact checker_bound n n c
  have := b (a+1)
  exact ⟨by omega,b a⟩

theorem gap_bounds (n : Nat) (hn : 20 ≤ n) (a : Nat) :
    n^2+2*n ≤ 10*(Digits.square n-total n (checker a))+73 ∧
    10*(Digits.square n-total n (checker a)) ≤ n^2+4*n+5 := by
  have := checker_half n a
  have := Corner.linear_surplus n hn
  have := Extension.square_upper_clean n (by omega)
  omega

theorem ratio_error (n : Nat) (hn : 37 ≤ n) (a : Nat) :
    6*total n (checker a) ≤ 5*Digits.square n ∧
    5*Digits.square n ≤ 6*total n (checker a)+2*n+3 := by
  have := checker_half n a
  have := Corner.linear_surplus n (by omega)
  have := Extension.square_upper_clean n (by omega)
  omega

/-- Cross-multiplied convergence, without division or a real-number library. -/
theorem checker_ratio (c : Nat) : ∃ N, ∀ n, N ≤ n → ∀ a,
    c * ((6*total n (checker a) : Int) - 5*Digits.square n).natAbs ≤ Digits.square n := by
  refine ⟨37+6*c,?_⟩
  intro n hn a
  have := ratio_error n (by omega) a
  have err : ((6*total n (checker a) : Int) - 5*Digits.square n).natAbs ≤ 3*n := by omega
  have e := Nat.mul_le_mul_left c err
  rw [← Nat.mul_assoc] at e
  have step := Nat.mul_le_mul_right n (show 2*(c*3) ≤ n by omega)
  rw [Nat.mul_assoc,← Nat.pow_two] at step
  have := Corner.linear_surplus n (by omega)
  omega

end GuardStrips.Terminal
