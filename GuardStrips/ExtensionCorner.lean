import GuardStrips.Extension

/-! For even side lengths two crossing sites can be occupied as well.
The corner planner chooses the orientation using only the three sites
at (0,0), (0,1), (1,0) of the original square. -/
namespace GuardStrips.Extension
open Rings
variable {n x y : Nat} {f : Field}

def tip (n i : Nat) := if idx n i = n+1 then 1 else 0

def cap (n : Nat) (a : Bool) : Nat → Nat := if a then tip n else gap n

def joined (n : Nat) (f : Field) (a : Bool) : Rigid.Grid := fun i j =>
  extend n f i j + cap n a j * cap n (!a) i

def Choice (n : Nat) (f : Field) (a : Bool) :=
  (a = true → box (old n f) (n+1) 0 ≤ 1) ∧ (a = false → box (old n f) 0 (n+1) ≤ 1)

theorem choose_corner (hn : 2 ≤ n) (hf : legal n f) : ∃ a, Choice n f a := by
  have e1 := hf 0 0 (by omega) (by omega)
  have e2 := hf 0 1 (by omega) (by omega)
  have e3 := hf 1 0 (by omega) (by omega)
  have e4 : f 0 0 + f 0 1 ≤ 1 ∨ f 0 0 + f 1 0 ≤ 1 := by
    simp [around,window,span,pad,show ¬ n < 1 by omega,show ¬ n < 2 by omega,
      show 1 < n by omega] at e1
    omega
  have i1 : (n+1+2)%(n+2) = 1 := by
    rw [show n+1+2 = 1+(n+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rcases e4 with h|h
  · refine ⟨true,?_⟩
    simp [Choice,box,triple,old,idx,pad,i1,show ¬ n < 1 by omega,show ¬ n < 2 by omega,
      Nat.mod_eq_of_lt (show 1 < n+2 by omega), Nat.mod_eq_of_lt (show 2 < n+2 by omega),
      Nat.mod_eq_of_lt (show n+1 < n+2 by omega),h]
  · refine ⟨false,?_⟩
    simp [Choice,box,triple,old,idx,pad,i1,show ¬ n < 1 by omega,show ¬ n < 2 by omega,
      Nat.mod_eq_of_lt (show 1 < n+2 by omega), Nat.mod_eq_of_lt (show 2 < n+2 by omega),
      Nat.mod_eq_of_lt (show n+1 < n+2 by omega),h]

theorem cap_old (hx : x < n) (a : Bool) : cap n a (x+1) = 0 := by
  cases a
  · exact (middle_old hx).1
  · simp [cap,tip,(middle_old hx).2.2,show x ≠ n by omega]

theorem cap_new (hx : n ≤ x) (lx : x < n+2) (a : Bool) :
    cap n a (x+1) ≤ 1 ∧ (a = true → cap n a (x+1) = 1 → x = n) := by
  cases a
  · simp [cap,(middle_new hx lx).1]
  · rcases (show n = x ∨ x = n+1 by omega) with rfl | rfl
    · simp [cap,tip,idx]
    · simp [cap,tip,idx]

theorem cap_around (hx : x < n) (a : Bool) :
    triple (cap n a) x ≤ 3 - span n x := by
  cases a <;> simp [triple,cap,gap,core,tip,idx,span,
    Nat.mod_eq_of_lt (show x < n+2 by omega),
    Nat.mod_eq_of_lt (show x+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show x+2 < n+2 by omega)]
  all_goals repeat' first | omega | split

theorem cap_cross (hn : 2 ≤ n) (hx : n ≤ x) (lx : x < n+2) (a : Bool) :
    triple (cap n a) x = if a then 1 else 2 := by
  cases a
  · exact (new_triple hn hx lx).2.1
  · rcases (show n = x ∨ x = n+1 by omega) with rfl | rfl
    · simp [cap,triple,tip,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
        Nat.mod_eq_of_lt (show n < n+2 by omega)]
    · simp [cap,triple,tip,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
        show (n+1+2)%(n+2) = 1 by
          rw [show n+1+2 = 1+(n+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)],
        show n ≠ 0 by omega]

theorem cap_marked (he : n%2 = 0) (hx : x < n) (ox : mark n (x+1) = 1)
    (a : Bool) (h : triple (cap n a) x ≠ 0) :
    x = 0 ∧ a = false ∧ triple (cap n a) x = 1 := by
  rw [(middle_old hx).2.1] at ox
  have small : x+1 < n := by omega
  cases a <;> simp [cap,tip,triple,gap,core,idx,
    Nat.mod_eq_of_lt (show x < n+2 by omega),
    Nat.mod_eq_of_lt (show x+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show x+2 < n+2 by omega)] at h ⊢
  all_goals repeat' first | omega | split | split at h

theorem mark_end (he : n%2 = 0) : triple (mark n) n = 0 := by
  simp [triple,mark,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega),
    Nat.mod_eq_of_lt (show n < n+2 by omega), show ¬ n+1 ≤ n by omega, he]

theorem joined_px (n : Nat) (f : Field) (a : Bool) : Rigid.PX (joined n f a) (n+2) := by
  intro i j
  cases a <;> simp [joined,px n f i j,cap,tip,gap,core,idx,Nat.add_mod_right] <;> rfl

theorem joined_py (n : Nat) (f : Field) (a : Bool) : Rigid.PY (joined n f a) (n+2) := by
  intro i j
  cases a <;> simp [joined,py n f i j,cap,tip,gap,core,idx,Nat.add_mod_right] <;> rfl

theorem joined_binary (hf : legal n f) (a : Bool) : Rigid.Binary (joined n f a) := by
  intro i j
  have z := binary hf i j
  by_cases h : cap n a j * cap n (!a) i = 0
  · simpa [joined,h] using z
  have cap_hit (k : Nat) (b : Bool) (hb : cap n b k ≠ 0) :
      cap n b k = 1 ∧ core n k = 0 ∧ mark n k = 0 := by
    cases b <;> simp [cap,gap,tip,core,mark] at hb ⊢
    all_goals repeat' first | omega | split | split at hb
  obtain ⟨u,s,t⟩ := cap_hit i (!a) (by intro e; simp [e] at h)
  obtain ⟨v,_,w⟩ := cap_hit j a (by intro e; simp [e] at h)
  have b := old_one hf j i
  rw [s,Nat.mul_zero] at b
  simp [joined,u,v,extend,t,w,show old n f j i = 0 by omega]

end GuardStrips.Extension
