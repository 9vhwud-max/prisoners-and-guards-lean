import GuardStrips.ExtensionOrient

/-! A single window at a crossing must be slack. In the horizontal
orientation the only possible first two masks are (9,9) and (14,8).
The lower two masks each have two fixed bits. A tie would force all
five sites in the third row and at least one of the last two sites
in the fourth row, contrary to the original corner constraint. -/
namespace GuardStrips.Extension
open Rings
variable {n : Nat} {f : Field}

def crossingTest : Bool := ([(9,9),(14,8)] : List (Nat × Nat)).all fun (a,b) =>
  (List.range 32).all fun c => (List.range 32).all fun d =>
    let t := Rigid.Tile.mk a b c d
    decide (c/2%4 = 3 → d/2%4 = 0 → Rigid.lhs t = Rigid.rhs t → c = 31 ∧ 8 ≤ d)

theorem crossing_check : crossingTest = true := by native_decide

theorem tie_condition (t : Rigid.Tile) (ht : Rigid.Valid t)
    (pair : (t.a = 9 ∧ t.b = 9) ∨ (t.a = 14 ∧ t.b = 8))
    (hc : t.c/2%4 = 3) (hd : t.d/2%4 = 0)
    (tie : Rigid.lhs t = Rigid.rhs t) : t.c = 31 ∧ 8 ≤ t.d := by
  have e := crossing_check
  simp only [crossingTest,List.all_eq_true,List.mem_range] at e
  have h := e (t.a,t.b) (by simp [pair]) t.c ht.2.2.1 t.d ht.2.2.2.1
  exact (of_decide_eq_true h) hc hd tie

private theorem mask_eq {g : Rigid.Grid} (p : Rigid.PX g (n+2)) (i : Nat) :
    Rigid.mask g i n = g i n + 2*g i (n+1) + 4*g i 0 + 8*g i 1 + 16*g i 2 := by
  have e (k : Nat) : g i (n+2+k) = g i k := by rw [Nat.add_comm, p]
  unfold Rigid.mask
  rw [e 0,e 1,e 2]

theorem crossing_obstruction (hn : 2 ≤ n) (hf : legal n f)
    {g : Rigid.Grid} (bin : Rigid.Binary g) (ok : Rigid.Law g)
    (p : Rigid.PX g (n+2)) (q : Rigid.PY g (n+2))
    (pair : (Rigid.mask g (n+1) n = 9 ∧ Rigid.mask g 0 n = 9) ∨
      (Rigid.mask g (n+1) n = 14 ∧ Rigid.mask g 0 n = 8))
    (tail : ∀ j, g 1 j = extend n f 1 j ∧ g 2 j = extend n f 2 j) :
    ¬ Rigid.Tight g := by
  intro sat
  have a := hf 0 0 (by omega) (by omega)
  have b := hf 1 0 (by omega) (by omega)
  have c := hf 0 1 (by omega) (by omega)
  have d := hf 1 1 (by omega) (by omega)
  have e := bin 1 n
  have z := bin 2 n
  have m1 : Rigid.mask g 1 n = g 1 n + 6 + 8*f 0 0 + 16*f 1 0 := by
    rw [mask_eq p,(tail (n+1)).1,(tail 0).1,(tail 1).1,(tail 2).1,
      gap_col hf (.inr rfl),gap_col hf (.inl rfl),
      (middle_old (n := n) (x := 0) (by omega)).2.1,
      original_cell f (x := 0) (y := 0) (by omega) (by omega),
      original_cell f (x := 1) (y := 0) (by omega) (by omega)]
  have m2 : Rigid.mask g 2 n = g 2 n + 8*f 0 1 + 16*f 1 1 := by
    rw [mask_eq p,(tail (n+1)).2,(tail 0).2,(tail 1).2,(tail 2).2,
      gap_col hf (.inr rfl),gap_col hf (.inl rfl),
      (middle_old (n := n) (x := 1) (by omega)).2.1,
      original_cell f (x := 0) (y := 1) (by omega) (by omega),
      original_cell f (x := 1) (y := 1) (by omega) (by omega)]
    omega
  have r (k : Nat) : Rigid.mask g (n+1+(1+k)) n = Rigid.mask g k n := by
    rw [show n+1+(1+k) = k+(n+2) by omega,Rigid.mask_py q]
  have h := tie_condition _ (ok (n+1) n) (by
    simp only [Rigid.window,r 0]; exact pair) (by
    simp only [Rigid.window,r 1]; omega) (by
    simp only [Rigid.window,r 2]; omega) (sat _ _)
  simp only [Rigid.window,r 1,r 2] at h
  simp [around,window,span,pad,show ¬ n < 1 by omega,show ¬ n < 2 by omega,
      show 1 < n by omega] at a
  omega

private theorem arm_values (hn : 2 ≤ n) :
    mark n n = n%2 ∧ gap n n = 0 ∧ mark n 1 = 1 ∧ gap n 1 = 0 ∧
    mark n 2 = 0 ∧ gap n 2 = 0 := by
  have x := middle_old (x := n-1) (n := n) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at x
  have u := middle_old (x := 0) (n := n) (by omega)
  have v := middle_old (x := 1) (n := n) (by omega)
  exact ⟨x.2.1,x.1,u.2.1,u.1,v.2.1,v.1⟩

theorem odd_not_tight (hn : 2 ≤ n) (he : n%2 = 1) (hf : legal n f) :
    ¬ Rigid.Tight (extend n f) := by
  apply crossing_obstruction hn hf (binary hf) (law hn hf) (px n f) (py n f)
  · left
    obtain ⟨a,_,b,_,c,_⟩ := arm_values hn
    have u := gap_row hf (.inr rfl)
    have v := gap_row hf (.inl rfl)
    simp only [mask_eq (px n f),u,v,a,b,c,he,(gap_info (n := n) (.inl rfl)).2.2,
        (gap_info (n := n) (.inr rfl)).2.2]
    decide
  · exact fun _ => ⟨rfl,rfl⟩

theorem even_not_tight (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f)
    (ha : Choice n f false) : ¬ Rigid.Tight (joined n f false) := by
  apply crossing_obstruction hn hf (joined_binary hf false) (joined_law hn he hf ha)
    (joined_px n f false) (joined_py n f false)
  · right
    obtain ⟨a,b,c,d,e,h⟩ := arm_values hn
    have u := gap_row hf (.inr rfl)
    have v := gap_row hf (.inl rfl)
    have s : tip n (n+1) = 1 := by
      simp [tip,idx,Nat.mod_eq_of_lt (show n+1 < n+2 by omega)]
    have t : tip n 0 = 0 := by simp [tip,idx]
    simp only [mask_eq (joined_px n f false),joined,show cap n false = gap n by rfl,
        show cap n (!false) = tip n by rfl,u,v,a,b,c,d,e,h,he,s,t,
        (gap_info (n := n) (.inl rfl)).2.2,(gap_info (n := n) (.inr rfl)).2.2,
        (gap_info (n := n) (.inl rfl)).2.1,(gap_info (n := n) (.inr rfl)).2.1]
    decide
  · intro j
    simp only [joined,cap_old (n := n) (x := 0) (by omega),
      cap_old (n := n) (x := 1) (by omega), Nat.mul_zero,Nat.add_zero,true_and]

end GuardStrips.Extension
