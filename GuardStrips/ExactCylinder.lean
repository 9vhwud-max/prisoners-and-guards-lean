import GuardStrips.Stripe
import GuardStrips.RigidCylinder

/-!
# Exact capacities on cylindrical king strips

Here the horizontal direction alone is periodic. In particular the
answer at height eight is different from that for a flat rectangle.
-/
namespace GuardStrips.Rigid

/-- Both an upper bound for every valid cylinder and an attaining board. -/
def CylinderCapacity (h L s : Nat) : Prop :=
  (∀ f, Cylinder f h L → total h L f ≤ s) ∧
  ∃ f, Cylinder f h L ∧ total h L f = s

variable {h L : Nat}

private theorem scale (q L : Nat) :
    (3*(5*q+3)+1)*L = 5*((3*q+2)*L) := by
  rw [← Nat.mul_assoc 5 (3*q+2) L, show 3*(5*q+3)+1 = 5*(3*q+2) by omega]

/-- A family of exact maxima for all even circumferences, also including
height three with arbitrary circumference. -/
theorem cylinder_exact (q : Nat) (hw : 3 ≤ L) (matchLength : q = 0 ∨ L%2 = 0) :
    CylinderCapacity (5*q+3) L ((3*q+2)*L) := by
  constructor
  · intro f cy
    have e := (cylinder_bound (by omega : 2 ≤ 5*q+3) hw cy).1
    rw [scale] at e
    omega
  · refine ⟨stripe L, stripe_cylinder q L, ?_⟩
    have count := stripe_count q L
    have z : q*(L%2) = 0 := by
      rcases matchLength with e|e <;> simp [e]
    rw [z, Nat.add_zero] at count
    exact count

/-- Complete classification of equality in the affine cylinder upper
bound. The seam statement alone forces only the height congruence. -/
theorem cylinder_equality_iff (hh : 2 ≤ h) (hw : 3 ≤ L) :
    (∃ f, Cylinder f h L ∧ 5*total h L f = (3*h+1)*L) ↔
    h%5=3 ∧ (h=3 ∨ L%2=0) := by
  constructor
  · rintro ⟨f, cy, e⟩
    exact (cylinder_bound hh hw cy).2 e
  · rintro ⟨hc, len⟩
    obtain ⟨q,rfl⟩ : ∃ q, h = 5*q+3 := ⟨h/5,by omega⟩
    obtain ⟨f, cy, e⟩ := (cylinder_exact q hw (by omega)).2
    exact ⟨f,cy,by rw [e,scale]⟩

/-- Odd circumference loses exactly one prisoner in height eight. -/
theorem cylinder_eight (hw : 3 ≤ L) :
    CylinderCapacity 8 L (5*L - L%2) := by
  constructor
  · intro f cy
    obtain ⟨ub, tie⟩ := cylinder_bound (by decide : 2 ≤ 8) hw cy
    omega
  · refine ⟨stripe L, stripe_cylinder 1 L, ?_⟩
    have e := stripe_count 1 L
    change total 8 L (stripe L) + 1*(L%2) = 5*L at e
    omega

end GuardStrips.Rigid
