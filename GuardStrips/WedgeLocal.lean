import GuardStrips.ArmModel
import GuardStrips.Cylinder
import GuardStrips.ExtensionOrient

/-! Local inputs to the triangular comparison. All four orientations of
an actual square inherit the same top and interior tests. Independent
five-layer phase choices still produce an exact stripe cylinder. -/
namespace GuardStrips.Arms
open Rings
open Rigid (triple Cylinder)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {f : Field}

private def flipDepth (n : Nat) (f : Field) : Field := fun x y => f x (n-1-y)

private theorem flip_legal (ok : legal n f) : legal n (flipDepth n f) := by
  have pad_eq (i j : Nat) : pad (flipDepth n f) n i j = pad f n i (n+1-j) := by
    unfold pad flipDepth
    split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), show n-1-(j-1)=n+1-j-1 by omega]
  intro x y hx hy
  have h := ok x (n-1-y) hx (by omega)
  have a : around (window (flipDepth n f) n x y) = around (window f n x (n-1-y)) := by
    simp only [around,window,pad_eq,show n+1-(y+0)=n-1-y+2 by omega,
      show n+1-(y+1)=n-1-y+1 by omega,show n+1-(y+2)=n-1-y+0 by omega]
    omega
  have b : span n y = span n (n-1-y) := by
    unfold span
    repeat' first | omega | split
  rw [a,b]
  exact h

theorem actual_legal (ok : legal n f) (v h : Bool) :
    legal n (fun x t => actual n f v h t x) := by
  cases v <;> cases h
  · exact ok
  · exact flip_legal ok
  · exact Extension.turn_legal ok
  · exact flip_legal (Extension.turn_legal ok)

theorem actual_bin (ok : legal n f) (v h : Bool) (t x : Nat) (ht : t<n) (hx : x<n) :
    actual n f v h t x ≤ 1 := by
  rcases actual_legal ok v h x t hx ht with e|⟨e,_⟩ <;> simp only at e <;> omega

theorem actual_top (ok : legal n f) (v h : Bool) (x : Nat) (hx : x+2<n)
    (occ : actual n f v h 0 (x+1)=1) :
    triple (actual n f v h) 0 x + triple (actual n f v h) 1 x ≤ 3 := by
  have a := actual_legal ok v h (x+1) 0 (by omega) (by omega)
  rcases a with z|⟨_,a⟩
  · simp only at z
    omega
  have l : span n (x+1) = 3 := by simp [span,show x+1+1<n by omega]
  have r : span n 0 = 2 := by simp [span,show 1<n by omega]
  rw [l,r] at a
  simp only [around,window,pad,true_or,or_true,ite_true] at a
  repeat' rw [ite_eq_right (by omega)] at a
  simp only [Nat.add_zero,Nat.succ_sub_one,Nat.reduceMul] at a
  unfold triple
  omega

theorem actual_body (ok : legal n f) (v h : Bool) (t x : Nat) (ht : t+2<n) (hx : x+2<n)
    (occ : actual n f v h (t+1) (x+1)=1) :
    triple (actual n f v h) t x + triple (actual n f v h) (t+1) x +
    triple (actual n f v h) (t+2) x ≤ 5 := by
  have a := actual_legal ok v h (x+1) (t+1) (by omega) (by omega)
  rcases a with z|⟨_,a⟩
  · simp only at z
    omega
  have l : span n (x+1) = 3 := by simp [span,show x+1+1<n by omega]
  have r : span n (t+1) = 3 := by simp [span,show t+1+1<n by omega]
  rw [l,r] at a
  simp only [around,window,pad] at a
  repeat' rw [ite_eq_right (by omega)] at a
  simp only [Nat.add_zero,Nat.succ_sub_one,Nat.reduceMul] at a
  unfold triple
  omega

private theorem target_value (p : Plan) (v h : Bool) (i j : Nat) :
    triple (target p v h) i j =
      if i%5=0 ∨ i%5=2 then 3 else if i%5=1 then 0 else 2 - (1+(j+1+p v h (i/5)))%2 := by
  unfold triple target Diagonal.stripe
  split
  · rfl
  split
  · rfl
  · omega

theorem target_cylinder (p : Plan) (v h : Bool) (k n : Nat) :
    Cylinder (target p v h) (5*k+3) (2*n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    unfold target Diagonal.stripe
    split <;> first | omega | split <;> omega
  · intro i j
    unfold target Diagonal.stripe
    split <;> first | rfl | split <;> first | rfl | omega
  · intro j _
    rw [target_value,target_value]
    simp
  · intro i j _ occ
    unfold target Diagonal.stripe at occ
    rw [target_value,target_value,target_value]
    have ranges : i%5=0 ∨ i%5=1 ∨ i%5=2 ∨ i%5=3 ∨ i%5=4 := by omega
    rcases ranges with e|e|e|e|e <;>
      simp [show (i+1)%5=(i%5+1)%5 by simp,show (i+2)%5=(i%5+2)%5 by simp,e] at occ ⊢
    all_goals try omega
    all_goals try rw [show (i+1)/5=i/5 by omega] at occ ⊢
    all_goals try rw [show (i+2)/5=i/5 by omega]
    all_goals omega
  · intro j _
    rw [target_value,target_value,show (5*k+3-2)%5=1 by omega,show (5*k+3-1)%5=2 by omega]
    simp

end GuardStrips.Arms
