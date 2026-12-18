import GuardStrips.ExchangeCollar

/-! The *signed* rim imbalance is independent of the full phase schedule.
This is true on every square, not just on the switched examples. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum sum_congr)
set_option maxHeartbeats 1000000

private def onRim (n : Nat) (a : Values) : Values := fun v h t x =>
  if rim n t x then a v h t x else 0

private theorem split_at (u v : Nat) (g : Nat → Nat) :
    sum (u+v) g = sum u g + sum v (fun i => g (u+i)) := by
  simp [sum,List.range_add,Function.comp_def]

private theorem four_same (p q : Plan) (v h : Bool) (t x : Nat) :
    sum 4 (fun i => target p v h t (x+i)) = sum 4 (fun i => target q v h t (x+i)) := by
  simp only [sum,show List.range 4 = [0,1,2,3] by rfl,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,target,Diagonal.stripe]
  split <;> first | rfl | split <;> first | rfl | omega

private theorem rim_line {n t : Nat} (ht : t < 5*blocks n) (p q : Plan) (v h : Bool) :
    line n (onRim n (target p)) v h t = line n (onRim n (target q)) v h t := by
  let m := n-2*t-18
  have sz : n-2*t-10=4+m+4 := by unfold blocks at ht; unfold m; omega
  let a (s : Plan) (i : Nat) := onRim n (target s) v h t (t+5+i)
  have endcap (s : Plan) (k : Nat) (e : k = 0 ∨ k = 4+m) :
      sum 4 (fun i => a s (k+i)) = sum 4 (fun i => target s v h t (t+5+k+i)) := by
    apply sum_congr
    intro i hi
    have r : rim n t (t+5+(k+i)) := by unfold m at e; unfold rim; omega
    simp only [a,onRim,r,ite_true]
    rw [Nat.add_assoc (t+5)]
  have mid : sum m (fun i => a p (4+i)) = sum m (fun i => a q (4+i)) := by
    apply sum_congr
    intro i hi
    have r : ¬rim n t (t+5+(4+i)) := by unfold m at hi; unfold rim; omega
    simp only [a,onRim,r,ite_false]
  have lo (s : Plan) : sum 4 (a s) = sum 4 (fun i => target s v h t (t+5+i)) := by
    simpa using endcap s 0 (.inl rfl)
  change sum (n-2*t-10) (a p) = sum (n-2*t-10) (a q)
  rw [sz,split_at (4+m) 4,split_at (4+m) 4,split_at 4 m,split_at 4 m,lo,lo,mid,
    endcap p _ (.inr rfl),endcap q _ (.inr rfl),four_same p q,four_same p q]

private theorem rim_target_eq (n : Nat) (p q : Plan) :
    amount n (onRim n (target p)) = amount n (onRim n (target q)) := by
  have step (v h : Bool) :
      sum (5*blocks n) (line n (onRim n (target p)) v h) =
      sum (5*blocks n) (line n (onRim n (target q)) v h) :=
    sum_congr (fun _ ht => rim_line ht p q v h)
  simp only [amount_sides,step]

private theorem plus {n : Nat} {a b c : Values}
    (e : ∀ v h t x, zone n t x → a v h t x + b v h t x = c v h t x) :
    amount n a + amount n b = amount n c :=
  Nat.le_antisymm (amount_pair (fun v h _ _ z => Nat.le_of_eq (e v h _ _ z)))
    (amount_le_add (fun v h _ _ t x y => Nat.le_of_eq (e v h _ _ ⟨t,x,y⟩).symm))

private theorem rim_identity (n : Nat) (f : Field) (p : Plan) :
    amount n (extra n f p) + amount n (onRim n (target p)) =
    amount n (missing n f p) + amount n (onRim n (actual n f)) := by
  let b : Values := fun v h t x => extra n f p v h t x + onRim n (target p) v h t x
  refine Eq.trans (plus (c:=b) (fun _ _ _ _ _ => rfl)) (Eq.symm (plus ?_))
  intro v h t x _
  unfold b extra missing onRim
  split <;> omega

theorem rim_phase_balance (n : Nat) (f : Field) (p q : Plan) :
    amount n (extra n f p) + amount n (missing n f q) =
    amount n (extra n f q) + amount n (missing n f p) := by
  have a := rim_identity n f p
  have b := rim_identity n f q
  rw [rim_target_eq n p q] at a
  omega

end GuardStrips.Arms
