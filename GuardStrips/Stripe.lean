import GuardStrips.Cylinder

/-!
# Matching cylinders at height 3 mod 5

Use q blocks F,E,F,H,H followed by F,E,F. A horizontal H row occupies
precisely the odd-numbered columns in one period (column numbers start
at zero). Even at odd circumference the two ends are not adjacent ones.
-/
namespace GuardStrips.Rigid

set_option Elab.async false

def alternate (L j : Nat) := (j%L)%2

def stripe (L i j : Nat) :=
  if i%5 = 0 ∨ i%5 = 2 then 1 else if i%5 = 1 then 0 else alternate L j

variable {L : Nat}

theorem stripe_binary (L : Nat) : Binary (stripe L) := by
  intro i j
  unfold stripe alternate
  repeat' first | omega | split

theorem stripe_px (L : Nat) : PX (stripe L) L := by
  intro i j
  simp [stripe, alternate]

private theorem adjacent (L j : Nat) :
    alternate L j + alternate L (j+1) ≤ 1 := by
  by_cases zero : L = 0
  · simp [zero, alternate]; omega
  have lt := Nat.mod_lt j (show 0 < L by omega)
  have div : (j+1)%L = (j%L+1)%L := by simp
  by_cases e : j%L+1 = L
  · simp [alternate, div, e]; omega
  · rw [Nat.mod_eq_of_lt (show j%L+1 < L by omega)] at div
    unfold alternate
    rw [div]
    omega

private theorem row_value (L i j : Nat) :
    triple (stripe L) i j =
      if i%5 = 0 ∨ i%5 = 2 then 3 else if i%5 = 1 then 0
      else alternate L j + alternate L (j+1) + alternate L (j+2) := by
  unfold triple stripe
  split <;> first | rfl | split <;> rfl

theorem stripe_cylinder (q L : Nat) : Cylinder (stripe L) (5*q+3) L := by
  refine ⟨stripe_binary L, stripe_px L, ?_, ?_, ?_⟩
  · intro j _
    rw [row_value, row_value]
    simp
  · intro i j _ centre
    have h := adjacent L j
    have h' : alternate L (j+1) + alternate L (j+2) ≤ 1 := adjacent L (j+1)
    have c : i%5=0 ∨ i%5=1 ∨ i%5=2 ∨ i%5=3 ∨ i%5=4 := by omega
    unfold stripe at centre
    rw [row_value, row_value, row_value]
    rcases c with r|r|r|r|r <;>
      simp [r,show (i+1)%5 = (i%5+1)%5 by simp,
        show (i+2)%5 = (i%5+2)%5 by simp] at centre ⊢ <;> omega
  · intro j _
    rw [row_value,row_value,show (5*q+3-2)%5=1 by omega,show (5*q+3-1)%5=2 by omega]
    simp

private theorem step (n : Nat) (f : Nat → Nat) :
    sum (n+1) f = sum n f + f n := by
  simp [sum,List.range_succ]

private theorem odd_sum (L : Nat) :
    2*sum L (alternate L) + L%2 = L := by
  have eq : sum L (alternate L) = sum L (fun j => j%2) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simp [alternate,Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  rw [eq]
  clear eq
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 => rfl
    | 1 => rfl
    | L+2 =>
      have prev := ih L (by omega)
      rw [step,step,show (L+2)%2 = L%2 by omega]
      rcases (show L%2 = 0 ∨ L%2 = 1 by omega) with e|e <;> omega

private theorem row_sum (L i : Nat) :
    sum L (stripe L i) =
      if i%5 = 0 ∨ i%5 = 2 then L else if i%5 = 1 then 0
      else sum L (alternate L) := by
  have const (m : Nat) : sum L (fun _ => m) = L*m := by
    induction L with
    | zero => simp [sum]
    | succ n ih => rw [step,ih,Nat.succ_mul]
  unfold stripe
  split
  · simpa using const 1
  split
  · simpa using const 0
  · rfl

theorem stripe_count (q L : Nat) :
    total (5*q+3) L (stripe L) + q*(L%2) = (3*q+2)*L := by
  unfold total
  induction q with
  | zero =>
    rw [show 5*0+3=0+1+1+1 by rfl,step,step,step,row_sum,row_sum,row_sum]
    simp [sum,Nat.two_mul]
  | succ q ih =>
    rw [show 5*(q+1)+3=(5*q+3)+1+1+1+1+1 by omega,step,step,step,step,step]
    have a := odd_sum L
    rw [row_sum L (5*q+3),row_sum L (5*q+3+1),row_sum L (5*q+3+1+1),
      row_sum L (5*q+3+1+1+1),row_sum L (5*q+3+1+1+1+1),
      show (5*q+3)%5=3 by omega,show (5*q+3+1)%5=4 by omega,
      show (5*q+3+1+1)%5=0 by omega,show (5*q+3+1+1+1)%5=1 by omega,
      show (5*q+3+1+1+1+1)%5=2 by omega, Nat.succ_mul q (L%2),
      show 3*(q+1)+2=3*q+2+3 by omega, Nat.add_mul (3*q+2) 3]
    simp
    omega

end GuardStrips.Rigid
