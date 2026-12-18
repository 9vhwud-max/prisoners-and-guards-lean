import GuardStrips.SwitchModel

/-! Counting simultaneous cross exchanges without enumerating choices.
The four translated copies of the selected centre indicator all have
the same population, since their support is away from the boundary. -/

namespace GuardStrips.Arms.Switch
open Rings Band

private def chosen (m : Nat) (s : Choice) (i j : Nat) : Prop :=
  ∃ a b, a < m ∧ b < m ∧ s a b = true ∧ i=X m b+1 ∧ j=Y a+1

private noncomputable def marks (m : Nat) (s : Choice) : Field := by
  classical
  exact fun i j => if chosen m s i j then 1 else 0

private theorem far (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice)
    (x y : Nat) (e : x < 2 ∨ y < 2 ∨ n ≤ x ∨ n ≤ y) : marks m s x y = 0 := by
  unfold marks
  exact ite_eq_right (by
    rintro ⟨a,b,ha,hb,_,u,v⟩
    unfold X at u
    unfold Y at v
    omega)

private theorem local_marks {m a b : Nat} {s : Choice}
    (ha : a<m) (hb : b<m) (pick : s a b = true) {x y : Nat}
    (fx : flip (X m b) (Y a) x y) (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
    marks m s (x+i) (y+j) =
       if x+i=X m b+1 ∧ y+j=Y a+1 then 1 else 0 := by
  classical
  have eq : chosen m s (x+i) (y+j) ↔ x+i=X m b+1 ∧ y+j=Y a+1 := by
    constructor
    · rintro ⟨c,d,hc,hd,_,u,v⟩
      unfold flip X Y at fx
      unfold X at u
      unfold Y at v
      unfold X Y
      omega
    · exact fun h => ⟨a,b,ha,hb,pick,h⟩
  simp [marks,eq]

private theorem mark_balance (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice)
    (x y : Nat) :
    board n m s x y + marks m s (x+1) y + marks m s (x+1) (y+2) =
      BandRepair.repaired n x y + marks m s x (y+1) + marks m s (x+2) (y+1) := by
  classical
  by_cases h : hit m s x y
  · rw [board,ite_eq_left h]
    obtain ⟨a,b,ha,hb,pick,fx⟩ := h
    have mk := local_marks ha hb pick fx
    have m1 := mk 1 0 (by decide) (by decide)
    have m2 := mk 1 2 (by decide) (by decide)
    have m3 := mk 0 1 (by decide) (by decide)
    have m4 := mk 2 1 (by decide) (by decide)
    simp only [Nat.add_zero] at m1 m3
    rw [m1,m2,m3,m4]
    unfold flip X Y at fx
    have eq : BandRepair.repaired n x y = Diagonal.stripe y x := by
      have e := Witness.matches_plan n (by omega) false false y x
        (by unfold blocks; omega) (by omega) (by omega)
      simpa [actual,target,Witness.plan] using e
    rw [eq]
    unfold X Y Diagonal.stripe
    repeat' first | omega | split
  have z (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) (b : i=1 ∨ j=1) (o : i ≠ j) :
      marks m s (x+i) (y+j) = 0 := by
    unfold marks
    apply ite_eq_right
    rintro ⟨a,c,ha,hc,pick,u,v⟩
    exact h ⟨a,c,ha,hc,pick,by unfold flip; omega⟩
  have m1 := z 1 0 (by decide) (by decide) (by decide) (by decide)
  have m3 := z 0 1 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.add_zero] at m1 m3
  rw [board,ite_eq_right h,m1,z 1 2 (by decide) (by decide) (by decide) (by decide),m3,
    z 2 1 (by decide) (by decide) (by decide) (by decide)]

private def row (n : Nat) (g : Nat → Nat) := ((List.range n).map g).sum

private theorem plus (n : Nat) (a b : Nat → Nat) :
    row n (fun i => a i + b i) = row n a + row n b := by
  unfold row
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,ih]
    omega

private theorem add (n : Nat) (a b : Field) :
    total n (fun x y => a x y + b x y) = total n a + total n b := by
  change row n (fun y => row n fun x => a x y + b x y) = _
  simp only [plus]
  rfl

private theorem row_eq {n : Nat} {a b : Nat → Nat}
    (h : ∀ i, i < n → a i = b i) : row n a = row n b :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

private theorem shift (n u : Nat) (g : Nat → Nat)
    (h : ∀ i, i < u → g i = g (i+n)) :
    row n (fun x => g (x+u)) = row n g := by
  have a (x y : Nat) : row (x+y) g = row x g + row y (fun i => g (i+x)) := by
    simp [row,List.range_add,Function.comp_def]
    rw [show (fun i => g (x+i)) = (fun i => g (i+x)) by funext i; rw [Nat.add_comm]]
  have e : row u g = row u (fun i => g (i+n)) := row_eq h
  have l := a u n
  rw [Nat.add_comm u n, a n u] at l
  omega

private theorem translated (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice)
    (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
    total n (fun x y => marks m s (x+i) (y+j)) = total n (marks m s) := by
  let f := marks m s
  have h (y : Nat) : row n (fun x => f (x+i) y) = row n (fun x => f x y) := by
    apply shift n i (fun x => f x y)
    intro x hx
    unfold f
    rw [far n m hn s x y (by omega),far n m hn s (x+n) y (by omega)]
  change row n (fun y => row n fun x => f (x+i) (y+j)) =
      row n (fun y => row n fun x => f x y)
  simp only [h]
  apply shift n j (fun y => row n fun x => f x y)
  intro y hy
  apply row_eq
  intro x _
  unfold f
  rw [far n m hn s x y (by omega),far n m hn s x (y+n) (by omega)]

theorem board_count (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice) :
    total n (board n m s) = total n (BandRepair.repaired n) := by
  have e : total n (fun x y =>
      board n m s x y + marks m s (x+1) (y+0) + marks m s (x+1) (y+2)) =
      total n (fun x y =>
      BandRepair.repaired n x y + marks m s (x+0) (y+1) + marks m s (x+2) (y+1)) := by
    apply congrArg (total n)
    funext x y
    exact mark_balance n m hn s x y
  simp only [add,
    translated n m hn s 1 0 (by decide) (by decide),
    translated n m hn s 1 2 (by decide) (by decide),
    translated n m hn s 0 1 (by decide) (by decide),
    translated n m hn s 2 1 (by decide) (by decide)] at e
  omega

end GuardStrips.Arms.Switch
