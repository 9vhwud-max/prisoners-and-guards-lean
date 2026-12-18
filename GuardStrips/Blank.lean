import GuardStrips.Board

/-! Replacing an existing column by guards preserves its neighbours' tests. -/
namespace GuardStrips

variable {h : Nat}

def blank (h : Nat) : Col h := ⟨0, Nat.two_pow_pos h⟩

private theorem count_blank (h : Nat) (rs : List Nat) :
    rs.countP (blank h).val.testBit = 0 := by
  apply List.countP_eq_zero.mpr
  simp [blank]

@[simp] theorem pop_blank (h : Nat) : pop (blank h) = 0 :=
  count_blank h (List.range h)

@[simp] theorem good_blank (a c : Option (Col h)) : good a (blank h) c = true := by
  simp [good, blank]

theorem good_blank_left {a b : Col h} {c : Option (Col h)}
    (ok : good (some a) b c = true) : good (some (blank h)) b c = true := by
  cases c <;> simp [good, count_blank] at ok ⊢ <;>
    intro i hi <;> exact (ok i hi).imp_right (by intro bound; omega)

theorem good_blank_right {b c : Col h} {a : Option (Col h)}
    (ok : good a b (some c) = true) : good a b (some (blank h)) = true := by
  cases a <;> simp [good, count_blank] at ok ⊢ <;>
    intro i hi <;> exact (ok i hi).imp_right (by intro bound; omega)

end GuardStrips
