import GuardStrips.Seeds

/-! All finite obligations use reduction in the Lean kernel. Split by
side length so that the temporary proof terms can be released. -/
namespace GuardStrips.Rings.Optimal

def near (n x y : Nat) : Bool :=
  decide (4 ≤ x ∧ 4 ≤ y ∧ x+4 < n ∧ y+4 < n ∧
    (x < 6 ∨ y < 6 ∨ n ≤ x+6 ∨ n ≤ y+6))

def shell (cut : Bool) (n : Nat) (g : Field) : Field := fun x y =>
  if inside n x y then g (x-5) (y-5) else ring cut (n%2) x y (n-1-x) (n-1-y)

def fits (cut : Bool) (n : Nat) (f : Field) (x y : Nat) :=
  test (degree cut n x y) (window f n x y)

def checkGrid (cut : Bool) (n : Nat) (g : Field) (seam : Bool) :=
  (List.range n).all fun x => (List.range n).all fun y =>
    (seam && !near n x y) || decide (test (degree cut n x y) (window g n x y))

/-- The large-size bound is deliberately stronger than the uniform one. -/
def quality (n s : Nat) : Prop :=
  3*n^2 ≤ 5*s + (if n = 7 then 7 else 5) ∧
  (15 ≤ n → 3*n^2 ≤ 5*s) ∧ (21 ≤ n → 3*n^2+2 ≤ 5*s)

instance (n s : Nat) : Decidable (quality n s) := by unfold quality; infer_instance

def validSmall (n : Nat) :=
  checkGrid true n (seed true n) false &&
    decide (quality n (total n (seed true n)))

def validCore (r : Nat) :=
  checkGrid false r (seed false r) false &&
    decide (3*r^2+22 ≤ 5*total r (seed false r))

def seamTest (cut : Bool) (r : Nat) :=
  checkGrid cut (r+10) (shell cut (r+10) (seed false r)) true

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def atSide (r : Nat) : Bool :=
  validSmall r && (if r < 32 then true else
    validCore r && seamTest true r && seamTest false r)

private theorem addSide (n : Nat)
    (old : (List.range n).all atSide = true) (ok : atSide n = true) :
    (List.range (n+1)).all atSide = true := by
  rw [List.range_succ]
  simp [old, ok]

private theorem checked0 : (List.range 0).all atSide = true := rfl
private theorem checked1 : (List.range 1).all atSide = true :=
  addSide 0 checked0 (by decide +kernel)
private theorem checked2 : (List.range 2).all atSide = true :=
  addSide 1 checked1 (by decide +kernel)
private theorem checked3 : (List.range 3).all atSide = true :=
  addSide 2 checked2 (by decide +kernel)
private theorem checked4 : (List.range 4).all atSide = true :=
  addSide 3 checked3 (by decide +kernel)
private theorem checked5 : (List.range 5).all atSide = true :=
  addSide 4 checked4 (by decide +kernel)
private theorem checked6 : (List.range 6).all atSide = true :=
  addSide 5 checked5 (by decide +kernel)
private theorem checked7 : (List.range 7).all atSide = true :=
  addSide 6 checked6 (by decide +kernel)
private theorem checked8 : (List.range 8).all atSide = true :=
  addSide 7 checked7 (by decide +kernel)
private theorem checked9 : (List.range 9).all atSide = true :=
  addSide 8 checked8 (by decide +kernel)
private theorem checked10 : (List.range 10).all atSide = true :=
  addSide 9 checked9 (by decide +kernel)
private theorem checked11 : (List.range 11).all atSide = true :=
  addSide 10 checked10 (by decide +kernel)
private theorem checked12 : (List.range 12).all atSide = true :=
  addSide 11 checked11 (by decide +kernel)
private theorem checked13 : (List.range 13).all atSide = true :=
  addSide 12 checked12 (by decide +kernel)
private theorem checked14 : (List.range 14).all atSide = true :=
  addSide 13 checked13 (by decide +kernel)
private theorem checked15 : (List.range 15).all atSide = true :=
  addSide 14 checked14 (by decide +kernel)
private theorem checked16 : (List.range 16).all atSide = true :=
  addSide 15 checked15 (by decide +kernel)
private theorem checked17 : (List.range 17).all atSide = true :=
  addSide 16 checked16 (by decide +kernel)
private theorem checked18 : (List.range 18).all atSide = true :=
  addSide 17 checked17 (by decide +kernel)
private theorem checked19 : (List.range 19).all atSide = true :=
  addSide 18 checked18 (by decide +kernel)
private theorem checked20 : (List.range 20).all atSide = true :=
  addSide 19 checked19 (by decide +kernel)
private theorem checked21 : (List.range 21).all atSide = true :=
  addSide 20 checked20 (by decide +kernel)
private theorem checked22 : (List.range 22).all atSide = true :=
  addSide 21 checked21 (by decide +kernel)
private theorem checked23 : (List.range 23).all atSide = true :=
  addSide 22 checked22 (by decide +kernel)
private theorem checked24 : (List.range 24).all atSide = true :=
  addSide 23 checked23 (by decide +kernel)
private theorem checked25 : (List.range 25).all atSide = true :=
  addSide 24 checked24 (by decide +kernel)
private theorem checked26 : (List.range 26).all atSide = true :=
  addSide 25 checked25 (by decide +kernel)
private theorem checked27 : (List.range 27).all atSide = true :=
  addSide 26 checked26 (by decide +kernel)
private theorem checked28 : (List.range 28).all atSide = true :=
  addSide 27 checked27 (by decide +kernel)
private theorem checked29 : (List.range 29).all atSide = true :=
  addSide 28 checked28 (by decide +kernel)
private theorem checked30 : (List.range 30).all atSide = true :=
  addSide 29 checked29 (by decide +kernel)
private theorem checked31 : (List.range 31).all atSide = true :=
  addSide 30 checked30 (by decide +kernel)
private theorem checked32 : (List.range 32).all atSide = true :=
  addSide 31 checked31 (by decide +kernel)
private theorem checked33 : (List.range 33).all atSide = true :=
  addSide 32 checked32 (by decide +kernel)
private theorem checked34 : (List.range 34).all atSide = true :=
  addSide 33 checked33 (by decide +kernel)
private theorem checked35 : (List.range 35).all atSide = true :=
  addSide 34 checked34 (by decide +kernel)
private theorem checked36 : (List.range 36).all atSide = true :=
  addSide 35 checked35 (by decide +kernel)
private theorem checked37 : (List.range 37).all atSide = true :=
  addSide 36 checked36 (by decide +kernel)
private theorem checked38 : (List.range 38).all atSide = true :=
  addSide 37 checked37 (by decide +kernel)
private theorem checked39 : (List.range 39).all atSide = true :=
  addSide 38 checked38 (by decide +kernel)
private theorem checked40 : (List.range 40).all atSide = true :=
  addSide 39 checked39 (by decide +kernel)
private theorem checked41 : (List.range 41).all atSide = true :=
  addSide 40 checked40 (by decide +kernel)
private theorem checked42 : (List.range 42).all atSide = true :=
  addSide 41 checked41 (by decide +kernel)

theorem small_ok (n : Nat) (hn : n < 42) : validSmall n = true := by
  have a := List.all_eq_true.mp checked42 n (List.mem_range.mpr hn)
  simp only [atSide, Bool.and_eq_true] at a
  exact a.1

theorem core_ok (r : Nat) (lo : 32 ≤ r) (hi : r < 42) :
    validCore r = true ∧ seamTest true r = true ∧ seamTest false r = true := by
  have a := List.all_eq_true.mp checked42 r (List.mem_range.mpr hi)
  simp only [atSide, ite_eq_right (show ¬ r < 32 by omega), Bool.and_eq_true] at a
  exact ⟨a.2.1.1, a.2.1.2, a.2.2⟩

theorem run_grid {cut only : Bool} {n x y : Nat} {g : Field}
    (ok : checkGrid cut n g only = true)
    (hx : x < n) (hy : y < n) (k : only = true → near n x y = true) :
    fits cut n g x y := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)
  cases only
  · simpa [fits] using h
  · simpa [fits, k rfl] using h

end GuardStrips.Rings.Optimal
