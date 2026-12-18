import GuardStrips.ArmSeed

/-! Exact alignment of opposite arms, including the short pieces
which the recursive ring assigns to a perpendicular side. -/
namespace GuardStrips.Arms.Witness
open Rings.Diagonal
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem stripe_eq {t u x y : Nat} (ht : t%5 = u%5) (hx : x%2 = y%2) :
    stripe t x = stripe u y := by
  unfold stripe
  rw [ht,show (1+x)%2=(1+y)%2 by omega]

theorem reflect {n t x : Nat} (hx : x < n) :
    stripe t (n-1-x+shift n) = stripe t x ∧ stripe t (n-1-x) = stripe t (x+shift n) := by
  unfold shift
  split <;> constructor <;> apply stripe_eq rfl <;> omega

private theorem corner_h {cut : Bool} {x t q : Nat} (hx : t+5 ≤ x)
    (guard : cut = false ∨ 4 ≤ t ∨ 9 ≤ x ∨ q ≠ 0) :
    corner cut q x t = stripe t (x+q) := by
  unfold corner
  rw [ite_eq_right (by grind), ite_eq_right (by omega),
      Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]

private theorem corner_v {cut : Bool} {x t q : Nat} (hx : t+5 ≤ x) :
    corner cut q t x = stripe t (x+q) := by
  unfold corner
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

private theorem horiz {n t x : Nat} {cut : Bool}
    (ht : t<10) (hx : t+5 ≤ x) (hr : x+t+5 < n) (far : Far cut n t x) :
    arm cut false (n%2) x t (n-1-x) = stripe t x ∧
    arm cut true (n%2) t (n-1-x) (n-1-t) = stripe t x := by
  unfold Far at far
  have a : corner cut 0 x t = stripe t x :=
    corner_h (q := 0) hx (by grind)
  have b : corner cut (shift n) (n-1-x) t = stripe t x := by
    rw [corner_h (by omega) (by unfold shift; grind), (reflect (by omega)).1]
  unfold shift at b
  constructor
  · by_cases h : x < 14
    · simpa [arm,h] using a
    by_cases r : n-1-x < 14
    · simpa [arm,h,r] using b
    simp [arm,h,r]
  · simpa [arm, show t < 14 by omega] using b

private theorem vert {n t x : Nat} {cut : Bool}
    (ht : t<10) (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    arm cut true (n%2) x t (n-1-x) = stripe t (x+shift n) ∧
    arm cut false (n%2) t (n-1-x) (n-1-t) = stripe t (x+shift n) := by
  have a : corner cut (shift n) t x = stripe t (x+shift n) := corner_v hx
  have b : corner cut 0 t (n-1-x) = stripe t (x+shift n) := by
    rw [corner_v (by omega),Nat.add_zero,(reflect (by omega)).2]
  constructor
  · by_cases h : x < 14
    · simpa [arm,h,shift] using a
    by_cases r : n-1-x < 14
    · simpa [arm,h,r] using b
    simp [arm,h,r,shift]
  · simpa [arm, show t < 14 by omega] using b

theorem outer {n t x : Nat} (cut : Bool) (hn : 40 ≤ n) (ht : t<10)
    (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    Agrees (paint cut n) cut n t x := by
  have c {i j : Nat} (h : i < 10 ∨ j < 10 ∨ n-1-i < 10 ∨ n-1-j < 10) :
      paint cut n i j = ring cut (n%2) i j (n-1-i) (n-1-j) := by
    rw [paint,ite_eq_right (by omega),ite_eq_right (by unfold inside; omega)]
  unfold Agrees
  rw [c (by omega),c (by omega),c (by omega),c (by omega),
      show n-1-(n-1-x) = x by omega, show n-1-(n-1-t) = t by omega]
  have v := vert (cut := cut) ht hx hr
  by_cases e : 10 ≤ n-1-x
  · refine ⟨?_,?_,fun far => ?_⟩
    · rw [ring,ite_eq_right (by omega),ite_eq_left (by omega),v.1]
    · rw [ring,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),v.1]
    have h := horiz ht hx hr far
    constructor
    · rw [ring,ite_eq_left (by omega),h.1]
    · rw [ring,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),h.1]
  · refine ⟨?_,?_,fun far => ?_⟩
    · rw [ring,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),v.2]
    · rw [ring,ite_eq_left (by omega),v.2]
    have h := horiz ht hx hr far
    constructor
    · rw [ring,ite_eq_right (by omega),ite_eq_left (by omega),h.2]
    · rw [ring,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),h.2]

end GuardStrips.Arms.Witness
