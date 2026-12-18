import GuardStrips.CornerNormal
import GuardStrips.RigidBridge

/-! A boundary-free formulation. An edit of the one infinite template
is supported in [12,m)². Only windows centred in [11,m]² need testing.
In particular no square boundary, core table, or schedule variable
occurs in the test. -/
namespace GuardStrips.SquareHall
open Rings

def template (x y : Nat) := Diagonal.corner false 0 x y

theorem template_period (x y k : Nat) :
    template (x+10*k) (y+10*k) = template x y :=
  (corner_phase x y 0 (10*k) rfl (by omega)).symm

def box (m x y : Nat) : Prop := 12≤x ∧ x<m ∧ 12≤y ∧ y<m
instance (m x y : Nat) : Decidable (box m x y) := by unfold box; infer_instance

def Supported (m : Nat) (f : Field) : Prop :=
  ∀ x y, ¬box m x y → f x y = template x y

def halo (m x y : Nat) : Prop := 11≤x ∧ x≤m ∧ 11≤y ∧ y≤m

def Checked (m : Nat) (f : Field) : Prop :=
  ∀ x y, halo m x y → test 8 (fun i j => f (x+i-1) (y+j-1))

def TemplateStable : Prop :=
  ∀ m, 12 ≤ m → ∀ f, Supported m f → Checked m f → total m f ≤ total m template

theorem nw_reference {n x y : Nat} (lo : 10≤x ∧ 10≤y)
    (hi : 2*x+50≤n ∧ 2*y+50≤n) :
    reference n x y = template x y := by
  have a := corner_profile false false lo hi
  simpa only [cornerAt,origin,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false,
    false_and,template] using a

namespace Normal
open Rigid (sum sum_add sum_congr sum_step)

variable {m n : Nat} {a f : Field}

/-- Equality of signed gains on squares with different sides. -/
private theorem interval (h : m≤n) (a b f g : Nat → Nat)
    (on : ∀ i, i<m → a i + g i = b i + f i)
    (off : ∀ i, m≤i → i<n → a i = b i) :
    sum n a + sum m g = sum n b + sum m f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    rw [Nat.add_zero,← sum_add,← sum_add]
    exact sum_congr on
  | succ k ih =>
    have e := ih (by omega) (fun i l r => off i l (by omega))
    rw [← Nat.add_assoc,sum_step,sum_step _ b,off _ (by omega) (by omega)]
    omega

theorem area {b g : Field} (h : m≤n)
    (on : ∀ x y, x<m → y<m → a x y + g x y = b x y + f x y)
    (off : ∀ x y, x<n → y<n → (m≤x ∨ m≤y) → a x y = b x y) :
    total n a + total m g = total n b + total m f := by
  change sum n (fun y => sum n (fun x => a x y)) + sum m (fun y => sum m (fun x => g x y)) =
    sum n (fun y => sum n (fun x => b x y)) + sum m (fun y => sum m (fun x => f x y))
  apply interval h
  · intro y hy
    exact interval h _ _ _ _ (fun x hx => on x y hx hy)
      (fun x l r => off x y r (by omega) (.inl l))
  · intro y l r
    exact sum_congr (fun x hx => off x y hx r (.inr l))

/-- The unique candidate obtained from a template edit at a given order. -/
def paste (m n : Nat) (f : Field) : Field := fun x y =>
  if box m x y then f x y else reference n x y

theorem paste_count (room : 2*m+52≤n) (h : Supported m f) :
    total n (paste m n f) + total m template = total n (reference n) + total m f := by
  apply area (by omega)
  · intro x y hx hy
    unfold paste
    split
    · rename_i inB
      unfold box at inB
      rw [nw_reference (by omega) (by omega),Nat.add_comm]
    · rename_i out
      rw [h x y out]
  · intro x y _ _ out
    exact ite_eq_right (by unfold box; omega)

private theorem board_test (n : Nat) (a : Field) :
    legal n a ↔ ∀ x y, x<n → y<n →
      test (span n x * span n y - 1) (window a n x y) := by
  have c (x y : Nat) (hx : x<n) (hy : y<n) : window a n x y 1 1 = a x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  constructor <;> intro ok x y hx hy <;> simpa only [test,c x y hx hy] using ok x y hx hy

private theorem same {x y : Nat} (room : 2*m+52≤n) (h : Supported m f)
    (near : halo m x y) (i j : Nat) (hi : i≤2) (hj : j≤2) :
    window (paste m n f) n x y i j = f (x+i-1) (y+j-1) := by
  unfold halo at near
  unfold window pad paste
  rw [ite_eq_right (by omega)]
  split
  · rfl
  · rename_i out
    rw [h _ _ out,nw_reference (by omega) (by omega)]

private theorem degree {x y : Nat} (room : 2*m+52≤n) (near : halo m x y) :
    span n x * span n y - 1 = 8 := by
  unfold halo at near
  simp [span,show x≠0 by omega,show y≠0 by omega,show x+1<n by omega,show y+1<n by omega]

theorem paste_iff (room : 2*m+52≤n) (h : Supported m f) :
    legal n (paste m n f) ↔ Checked m f := by
  rw [board_test]
  constructor
  · intro ok x y near
    have t := near
    unfold halo at t
    exact test_transfer (degree room near).symm
      (fun i j hi hj => (same room h near i j hi hj).symm) (ok x y (by omega) (by omega))
  · intro ok x y hx hy
    by_cases near : halo m x y
    · exact test_transfer (degree room near) (same room h near) (ok x y near)
    have base := (board_test n (reference n)).mp (BandRepair.repaired_legal n (by omega))
    apply test_transfer rfl _ (base x y hx hy)
    intro i j hi hj
    unfold halo at near
    have out : ¬box m (x+i-1) (y+j-1) := by unfold box; omega
    simp only [window,pad,paste,out,ite_false]

end Normal
end GuardStrips.SquareHall
