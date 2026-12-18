import GuardStrips.SwitchModel

/-!
# A large straight-arm distance invisible to the fringe

The optional crosses lie in the interior of the top arm; none hits any
rim. Each active cross flips four entries on F, E, F rows, whose target
does not depend on the phase. The lower bound therefore holds for every
schedule, not just for the schedule inherited from the witness.
-/
namespace GuardStrips.Arms.Switch
open Rings Band

variable {n m t x : Nat} {s : Choice} {v h : Bool}

private theorem untouched (hn : 20*m+60 ≤ n) (z : zone n t x) (r : rim n t x) :
    actual n (board n m s) v h t x =
      actual n (BandRepair.repaired n) v h t x := by
  have clear (i j : Nat) (a : hit m s i j) : j+9 ≤ i ∧ i+j+9 < n ∧ 2*j < n := by
    obtain ⟨a,b,ha,hb,_,w⟩ := a
    unfold flip X Y at w
    omega
  have a : ¬hit m s x t := by
    intro q
    have := clear _ _ q
    unfold rim at r
    omega
  have b : ¬hit m s x (n-1-t) := by
    intro q
    have := clear _ _ q
    unfold zone at z
    omega
  have c : ¬hit m s t x := by
    intro q
    have := clear _ _ q
    unfold zone at z
    omega
  have d : ¬hit m s (n-1-t) x := by
    intro q
    have := clear _ _ q
    unfold zone at z
    omega
  cases v <;> cases h <;> simp [actual,board,a,b,c,d]

private theorem amount_vanish (g : Values) (eq : ∀ v h t x, zone n t x → g v h t x = 0) :
    amount n g = 0 := by
  have row (v h : Bool) (t : Nat) (ht : t < 5*blocks n) : line n g v h t = 0 := by
    let l := List.range (n-2*t-10)
    have q : (l.map fun i => g v h t (t+5+i)) = l.map (fun _ => 0) := by
      apply List.map_congr_left
      intro i hi
      have := List.mem_range.mp hi
      apply eq
      unfold zone
      omega
    have zero (a : List Nat) : (a.map fun _ => 0).sum = 0 := by
      induction a <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
    exact congrArg List.sum q |>.trans (zero l)
  have shell (t : Nat) (ht : t < 5*blocks n) : layer n g t = 0 := by
    simp [layer,row _ _ t ht]
  have aux (j k : Nat) (hi : j+5*k ≤ 5*blocks n) : fold n g j k = 0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [fold,ih (j+5) (by omega),block,shell j (by omega),shell (j+1) (by omega),
        shell (j+2) (by omega),shell (j+3) (by omega),shell (j+4) (by omega)]
  exact aux 0 _ (by omega)

/-- No choice of the bulk switches changes any fringe bit. -/
theorem board_edge (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice) :
    edgeDistance n (board n m s) (Witness.plan n) = 0 := by
  have fixed (v h : Bool) (t x : Nat) (z : zone n t x) (r : rim n t x) :
      actual n (board n m s) v h t x = target (Witness.plan n) v h t x :=
    (untouched hn z r).trans (Witness.matches_plan n (by omega) v h t x z.1 z.2.1 z.2.2)
  unfold edgeDistance
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · apply amount_vanish
    intro v h t x z
    rw [extra]
    split
    · rename_i r
      rw [fixed v h t x z r,Nat.sub_self]
    · rfl
  · apply amount_vanish
    intro v h t x z
    rw [missing]
    split
    · rename_i r
      rw [fixed v h t x z r,Nat.sub_self]
    · rfl

private theorem changed (hn : 20*m+60 ≤ n) (p : Plan) (z : zone n t x)
    (fixed : t%5 ≤ 2) (w : hit m allOn x t) :
    diff n (board n m allOn) p false false t x = 1 := by
  have eq : target p false false t x = target (Witness.plan n) false false t x := by
    rcases (show t%5 = 0 ∨ t%5 = 1 ∨ t%5 = 2 by omega) with r|r|r <;>
      simp [target,Diagonal.stripe,r]
  have witness := Witness.matches_plan n (by omega) false false t x z.1 z.2.1 z.2.2
  rw [diff,eq,← witness]
  have br : board n m allOn x t = 1 - BandRepair.repaired n x t := by
    rw [board,ite_eq_left w]
  change (if board n m allOn x t = BandRepair.repaired n x t then 0 else 1) = 1
  rw [br,ite_eq_right (by omega)]

private def pref (g : Nat → Nat) (a : Nat) := ((List.range a).map g).sum

private theorem step (g : Nat → Nat) (a : Nat) : pref g (a+1) = pref g a + g a := by
  simp [pref,List.range_succ]

private theorem larger (g : Nat → Nat) {a b : Nat} (hab : a ≤ b) : pref g a ≤ pref g b := by
  induction b with
  | zero => rw [show a=0 by omega]; omega
  | succ b ih =>
    by_cases ht : a ≤ b
    · rw [step]
      have := ih ht
      omega
    · rw [show a=b+1 by omega]; omega

private theorem sparse (g : Nat → Nat) (a d k : Nat)
    (hits : ∀ i, i<k → d ≤ g (a+6*i) + g (a+6*i+2)) : d*k ≤ pref g (a+6*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (fun i hi => hits i (by omega))
    have := hits k (by omega)
    have p := larger g (a:=a+6*k+3) (b:=a+6*(k+1)) (by omega)
    rw [step g (a+6*k+2),step g (a+6*k+1),step g (a+6*k)] at p
    rw [Nat.mul_succ]
    omega

private theorem many (hn : 20*m+60 ≤ n) (p : Plan) (d a : Nat)
    (ht : t ≤ 5*m+2) (ha : a+t ≤ 6*m+16)
    (hits : ∀ i, i<m → d ≤ diff n (board n m allOn) p false false t (t+5+(a+6*i)) +
      diff n (board n m allOn) p false false t (t+5+(a+6*i+2))) :
    d*m ≤ layer n (diff n (board n m allOn) p) t := by
  let q := fun i => diff n (board n m allOn) p false false t (t+5+i)
  have h := sparse q a d m hits
  have w : d*m ≤ line n (diff n (board n m allOn) p) false false t :=
    Nat.le_trans h (larger q (b:=n-2*t-10) (by omega))
  unfold layer
  omega

private theorem switches (hn : 20*m+60 ≤ n) (p : Plan) (a : Nat) (ha : a < m) :
    4*m ≤ block n (diff n (board n m allOn) p) (5*a+5) := by
  have gap (i j b : Nat) (hb : b < m) (ch : flip (X m b) (Y a) i j) :
      diff n (board n m allOn) p false false j i = 1 := by
    have u : hit m allOn i j := ⟨a,b,ha,hb,rfl,ch⟩
    unfold flip X Y at ch
    apply changed hn p _ _ u
    · unfold zone blocks
      omega
    · omega
  have row (t : Nat) (ht : t=5*a+5 ∨ t=5*a+5+2) :
      1*m ≤ layer n (diff n (board n m allOn) p) t := by
    refine many hn p 1 (6*m+16-(t+5)) (by omega) (by omega) ?_
    intro i hi
    have c := gap (t+5+(6*m+16-(t+5)+6*i)) t i hi (by unfold flip X Y; omega)
    omega
  have middle : 2*m ≤ layer n (diff n (board n m allOn) p) (5*a+5+1) := by
    let t := 5*a+5+1
    refine many hn p 2 (6*m+15-(t+5)) (by omega) (by omega) ?_
    intro i hi
    have l := gap (t+5+(6*m+15-(t+5)+6*i)) t i hi (by unfold flip X Y t; omega)
    have r := gap (t+5+(6*m+15-(t+5)+6*i+2)) t i hi (by unfold flip X Y t; omega)
    unfold t at *
    omega
  have := row (5*a+5) (by omega)
  have := row (5*a+5+2) (by omega)
  unfold block
  omega

/-- The distance is quadratic already on the forced F,E,F entries. -/
theorem four_distance (n m : Nat) (hn : 20*m+60 ≤ n) (p : Plan) :
    4*(m*m) ≤ distance n (board n m allOn) p := by
  let g := diff n (board n m allOn) p
  have run (a q k : Nat) (ha : a+q ≤ m) (hq : q ≤ k) : (4*m)*q ≤ fold n g (5*a+5) k := by
    induction q generalizing a k with
    | zero => simp
    | succ q ih =>
      cases k with
      | zero => omega
      | succ k =>
        have here : 4*m ≤ block n g (5*a+5) := switches hn p a (by omega)
        have tail := ih (a+1) k (by omega) (by omega)
        rw [show 5*(a+1)+5=5*a+5+5 by omega] at tail
        rw [fold,Nat.mul_succ]
        omega
  have b : 1+m ≤ blocks n := by unfold blocks; omega
  have h := run 0 m (blocks n-1) (by omega) (by omega)
  change (4*(m*m)) ≤ fold n g 0 (blocks n)
  rw [show blocks n = blocks n-1+1 by omega,fold,← Nat.mul_assoc]
  exact Nat.le_trans h (Nat.le_add_left _ _)

theorem board_distance (n m : Nat) (hn : 20*m+60 ≤ n) (p : Plan) :
    m*m ≤ distance n (board n m allOn) p := by
  have := four_distance n m hn p
  omega

end GuardStrips.Arms.Switch
