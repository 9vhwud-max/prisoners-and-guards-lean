import GuardStrips.CircuitCostThree

/-! # The first hole need not be a cheapest hole

The least deleted site in the fixed (x+y,x) ordering sees seven
occupied neighbours, four unchanged and three new. Restoring it
while leaving the other holes alone must remove all three requests.
The example is an ordinary legal edit, not a positive edit. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.FirstSharp
open Hall Rings Front
set_option maxHeartbeats 2000000

def A : List Point := [(24,20),(23,21),(24,21)]
def H : List Point := [(23,20),(25,20),(22,22),(23,22),(24,22)]
def board : Field := fun x y =>
  if (x,y) ∈ A then 1 else if (x,y) ∈ H then 0 else reference 120 x y

private theorem checked :
    ((cells 120).all fun p =>
      decide (test (span 120 p.1 * span 120 p.2 - 1) (window board 120 p.1 p.2))) = true ∧
    plus 120 board = A ∧ minus 120 board = H ∧
    board 22 19 = 1 ∧ board 22 20 = 1 ∧ board 22 21 = 1 ∧ board 24 19 = 1 := by
  native_decide

theorem source : Edit 120 board ∧ plus 120 board = A ∧ minus 120 board = H ∧
    First 120 board (23,20) := by
  obtain ⟨v,a,d,_⟩ := checked
  refine ⟨⟨?_,?_⟩,a,d,?_⟩
  · intro x y hx hy
    have z := of_decide_eq_true (List.all_eq_true.mp v (x,y) (cells_mem.mpr ⟨hx,hy⟩))
    have e : window board 120 x y 1 1 = board x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    simpa only [test,e] using z
  · change ∀ p ∈ plus 120 board ++ minus 120 board, NW 120 p
    rw [a,d]
    unfold NW
    decide
  rw [First,d]
  decide

theorem lower {D : Point → Prop} (ok : legal 120 (undo 120 board D (fun z => z=(23,20)))) :
    3 ≤ count (plus 120 board) D := by
  classical
  let u := undo 120 board D (fun z => z=(23,20))
  obtain ⟨_,a,d,_⟩ := source
  have old (p : Point) (no : p ∉ A) (on : board p.1 p.2 = 1) : u p.1 p.2 = 1 := by
    simp only [u,undo,Prod.eta,a,no,false_and,ite_false,on,ite_self]
  have paid (p : Point) (m : p ∈ A) :
      1 ≤ (if D p then 1 else 0) + u p.1 p.2 := by
    have on := (extras_mem.mp (a.symm ▸ m : p ∈ plus 120 board)).2.2.1
    unfold u undo
    simp only [Prod.eta,a,m,true_and,on,ite_self]
    split <;> omega
  have live : u 23 20 = 1 := by
    simp only [u,undo,a,d,show (23,20) ∉ A by decide,show (23,20) ∈ H by decide,
      false_and,true_and,ite_false,ite_true]
  have w := ok 23 20 (by decide) (by decide)
  change u 23 20 = 0 ∨ u 23 20 = 1 ∧ 2 * around (window u 120 23 20) ≤ 8 at w
  have atMost := (w.resolve_left (by omega)).2
  have cell (i j : Nat) (hi : i≤2) (hj : j≤2) :
      window u 120 23 20 i j = u (22+i) (19+j) := by
    unfold window pad
    rw [ite_eq_right (by omega),show 23+i-1=22+i by omega,show 20+j-1=19+j by omega]
  obtain ⟨w1,w2,w3,w4⟩ := checked.2.2.2
  have h1 : u 22 19 = 1 := old (22,19) (by decide) w1
  have h2 : u 22 20 = 1 := old (22,20) (by decide) w2
  have h3 : u 22 21 = 1 := old (22,21) (by decide) w3
  have h4 : u 24 19 = 1 := old (24,19) (by decide) w4
  have v1 := paid (24,20) (by decide)
  have v2 := paid (23,21) (by decide)
  have v3 := paid (24,21) (by decide)
  rw [a]
  simp only [A,count_cons,count_nil]
  simp only [around,cell 0 0 (by decide) (by decide),
    cell 1 0 (by decide) (by decide),cell 2 0 (by decide) (by decide),
    cell 0 1 (by decide) (by decide),cell 2 1 (by decide) (by decide),
    cell 0 2 (by decide) (by decide),cell 1 2 (by decide) (by decide),
    cell 2 2 (by decide) (by decide),Nat.reduceAdd] at atMost
  simp only at v1 v2 v3
  omega

theorem exact_three :
    (∀ D, legal 120 (undo 120 board D (fun z => z=(23,20))) → 3 ≤ count (plus 120 board) D) ∧
    ∃ D, legal 120 (undo 120 board D (fun z => z=(23,20))) ∧ count (plus 120 board) D = 3 := by
  obtain ⟨e,_,_,m⟩ := source
  obtain ⟨ds,b,s,h⟩ := triple (by decide) e m
  have ok := shield_legal (by decide) e.ok m.1 s h
  have cap : count (plus 120 board) (fun p => p ∈ ds) ≤ 3 :=
    Nat.le_trans ((select_nodup (extras_nodup _ _ _) _).length_le_of_subset
      (fun _ u => (mem_select.mp u).2)) b
  exact ⟨fun _ => lower,_,ok,Nat.le_antisymm cap (lower ok)⟩

end GuardStrips.SquareHall.RigidCut.Cost.FirstSharp
