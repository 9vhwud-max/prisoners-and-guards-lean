import GuardStrips.ExtensionTight

namespace GuardStrips.Extension
open Rings

private theorem strict_density {L : Nat} {g : Rigid.Grid} (bin : Rigid.Binary g)
    (ok : Rigid.Law g) (p : Rigid.PX g (L+2)) (q : Rigid.PY g (L+2))
    (strict : ¬ Rigid.Tight g) :
    5 * Rigid.total (L+2) (L+2) g < 3*((L+2)*(L+2)) := by
  have h := Rigid.density_upper bin ok p q
  have ne := fun e => strict (Rigid.tight_of_eq bin ok (by omega) (by omega) p q e)
  exact Nat.lt_of_le_of_ne h ne

/-- Accounting for one strict crossing window gives a uniform additive
constant of 1 in the integer inequality. -/
theorem legal_upper_strict {n : Nat} {f : Field} (hn : 2 ≤ n) (hf : legal n f) :
    5 * total n f ≤ 3*n^2 + 2*n + 1 := by
  rw [Nat.pow_two]
  by_cases he : n%2 = 0
  · obtain ⟨g,hg,eq,ha⟩ := oriented hn hf
    have h := strict_density (joined_binary hg false) (joined_law hn he hg ha)
      (joined_px n g false) (joined_py n g false) (even_not_tight hn he hg ha)
    rw [joined_count hg,eq,Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at h
    omega
  · have h := strict_density (binary hf) (law hn hf) (px n f) (py n f)
      (odd_not_tight hn (by omega) hf)
    rw [extend_count hf,Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at h
    omega

theorem square_upper_strict (n : Nat) (hn : 2 ≤ n) :
    5 * Digits.square n ≤ 3*n^2 + 2*n + 1 := by
  obtain ⟨f,hf,eq⟩ := (exact_square n (by omega)).2
  rw [← eq]
  exact legal_upper_strict hn hf

/-- The residual +1 can never be attained modulo five. -/
theorem remove_unit (n p : Nat) (h : 5 * p ≤ 3*n^2 + 2*n + 1) :
    5 * p ≤ 3*n^2 + 2*n := by
  have ne : (3*n^2 + 2*n + 1)%5 ≠ 0 := by
    rw [Nat.pow_two, Nat.add_mod, Nat.add_mod (3*(n*n)), Nat.mul_mod 3,
      Nat.mul_mod n, Nat.mul_mod 2]
    have r : n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
    rcases r with e|e|e|e|e <;> rw [e] <;> decide
  omega

theorem square_upper_clean (n : Nat) (hn : 2 ≤ n) :
    5 * Digits.square n ≤ 3*n^2 + 2*n :=
  remove_unit n _ (square_upper_strict n hn)

end GuardStrips.Extension
