import GuardStrips.RadiusHall
import GuardStrips.CreditIdentity

/-! # The exact boundary term at radius eight

The only new face holes besides the literal missing cells come from
the intersection cleared on the two ends of the final row. -/
namespace GuardStrips.Arms.Exchange
open Rings Band
open Rigid (sum)

private def last (n : Nat) (g : Values) : Values := fun v h t x =>
  if t+1=5*blocks n then g v h t x else 0

private def middle (n : Nat) (f : Field) : Values := fun v h t x =>
  if rim n t x then 0 else actual n f v h t x

private theorem sum_eq {m : Nat} {a b : Nat → Nat}
    (e : ∀ i, i < m → a i = b i) : sum m a = sum m b :=
  congrArg List.sum (List.map_congr_left fun i hi => e i (List.mem_range.mp hi))

private theorem split_sum (a b : Nat) (g : Nat → Nat) :
    sum (a+b) g = sum a g + sum b (fun i => g (a+i)) := by
  simp [sum,List.range_add,Function.comp_def]

private theorem zero (k : Nat) : sum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [split_sum k 1,ih]; rfl

private theorem last_sum (n : Nat) (g : Values) (v h : Bool) :
    sum (5*blocks n) (line n (last n g) v h) =
      if 5*blocks n = 0 then 0 else line n g v h (5*blocks n-1) := by
  cases e : 5*blocks n with
  | zero => rfl
  | succ m =>
    have pre : sum m (line n (last n g) v h) = 0 := by
      rw [← zero m]
      apply sum_eq
      intro t ht
      change sum (n-2*t-10) _ = 0
      rw [← zero (n-2*t-10)]
      apply sum_eq
      intro i _
      exact ite_eq_right (by omega)
    have hit : line n (last n g) v h m = line n g v h m := by
      simp [line,last,e]
    rw [split_sum m 1,pre]
    change 0 + (line n (last n g) v h (m+0) + 0) = _
    simp [hit]

private theorem last_middle (n : Nat) (f : Field) (v h : Bool) :
    sum (5*blocks n) (line n (last n (middle n f)) v h) = clearMiddle n f v h := by
  rw [last_sum,clearMiddle]
  dsimp only
  by_cases e : 5*blocks n=0
  · simp [e]
  rw [ite_eq_right e,ite_eq_right e]
  let t := 5*blocks n-1
  let m := n-2*t-18
  let g := fun i => middle n f v h t (t+5+i)
  have len : n-2*t-10=4+m+4 := by
    unfold m t
    unfold blocks at *
    omega
  have lo : sum 4 g = 0 := by
    rw [← zero 4]
    apply sum_eq
    intro i hi
    unfold g middle
    exact ite_eq_left (by unfold rim; omega)
  have hi : sum 4 (fun i => g (4+m+i)) = 0 := by
    rw [← zero 4]
    apply sum_eq
    intro i _
    unfold g middle
    exact ite_eq_left (by unfold rim; omega)
  change sum (n-2*t-10) g = sum m (fun i => actual n f v h t (t+9+i))
  rw [len,split_sum (4+m) 4,split_sum 4 m,lo,hi,Nat.zero_add,Nat.add_zero]
  apply sum_eq
  intro i i_lt
  unfold g middle
  have off : ¬rim n t (t+5+(4+i)) := by unfold m at i_lt; unfold rim; omega
  rw [ite_eq_right off,show t+5+(4+i)=t+9+i by omega]

private theorem add_amount (n : Nat) (a b : Values) :
    amount n a + amount n b = amount n (fun v h t x => a v h t x+b v h t x) :=
  Nat.le_antisymm (amount_pair (fun _ _ _ _ _ => Nat.le_refl _))
    (amount_le_add (fun _ _ _ _ _ _ _ => Nat.le_refl _))

theorem radius8_identity (n : Nat) (f : Field) (p : Plan) :
    (localHoles n f p 8).length + centralLoss n f =
      amount n (missing n f p) + clearing n f p := by
  have tail : amount n (last n (retained n f p)) = clearing n f p := by
    simp only [amount_sides,last_sum,clearing,clearSide]
  have mid : amount n (last n (middle n f)) = centralLoss n f := by
    simp only [amount_sides,last_middle,centralLoss]
  rw [radius_count,← mid,← tail,add_amount,add_amount]
  have e (v h : Bool) (t x : Nat) (z : zone n t x) :
      gain n f p (face n) v h t x + last n (middle n f) v h t x =
      missing n f p v h t x + last n (retained n f p) v h t x := by
    by_cases r : rim n t x <;> by_cases q : t+1=5*blocks n <;>
      simp [gain,graft,face,z,last,middle,retained,missing,r,q] <;> omega
  exact Nat.le_antisymm
    (exchange_mono _ _ _ fun v h t x z => Nat.le_of_eq (e v h t x z))
    (exchange_mono _ _ _ fun v h t x z => Nat.le_of_eq (e v h t x z).symm)

theorem radius8_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    (localHoles n f p 8).length ≤ amount n (missing n f p)+16 := by
  have := radius8_identity n f p
  have := clearing_range n hn f ok p
  omega

end GuardStrips.Arms.Exchange
