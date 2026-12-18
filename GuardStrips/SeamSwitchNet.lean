import GuardStrips.SeamSwitchRim

/-! The switches move occupants between adjacent seam words but do not
change the total seam population or the first and last states. Thus the
signed (not the positive) sum of their Bellman gaps is invariant. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings Band
set_option maxHeartbeats 2000000

theorem same_core (n m : Nat) (hn : 20*m+40 ≤ n) :
    core n (board n m) = core n (BandRepair.repaired n) := by
  let t := 5*blocks n
  let l := List.range (n-2*t)
  change (l.map fun j => (l.map fun i => board n m (t+i) (t+j)).sum).sum =
         (l.map fun j => (l.map fun i => BandRepair.repaired n (t+i) (t+j)).sum).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply unchanged
  intro b hb
  unfold Switch.flip cy t blocks
  omega

private theorem trace_end {n m t : Nat} (hn : 20*m+40 ≤ n) (e s : Bool)
    (ht : t≤1 ∨ (5*blocks n≤t ∧ t≤5*blocks n+1)) :
    trace n (board n m) e s t = trace n (BandRepair.repaired n) e s t := by
  have eq : (List.range 9).map (fun i => decide (Band.view n (board n m) e s t i = 1)) =
      (List.range 9).map (fun i => decide (Band.view n (BandRepair.repaired n) e s t i = 1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have val : Band.view n (board n m) e s t i = Band.view n (BandRepair.repaired n) e s t i := by
      unfold Band.view
      apply unchanged
      intro b hb
      unfold blocks at ht
      unfold Switch.flip cy
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [val]
  apply Fin.ext
  exact congrArg (fun l => (BitVec.ofBoolListLE l).toNat) eq

theorem same_boundary (n m : Nat) (hn : 20*m+40 ≤ n) (t : Nat)
    (ht : t=0 ∨ t=5*blocks n) :
    boundary n (board n m) t = boundary n (BandRepair.repaired n) t := by
  have a (e s : Bool) := trace_end (t:=t) hn e s (by omega)
  have b (e s : Bool) := trace_end (t:=t+1) hn e s (by omega)
  simp only [boundary,four,potential,a,b]

private theorem base_arms (n : Nat) (hn : 20 ≤ n) :
    amount n (actual n (BandRepair.repaired n)) = arms (coreSide n) (blocks n) := by
  have a := amount_actual_le n hn _ (BandRepair.repaired_legal n hn) (Witness.plan n)
  rw [repaired_distance n hn, Nat.add_zero] at a
  refine Nat.le_antisymm a ?_
  rw [← amount_target n hn (Witness.plan n)]
  have h : amount n (target (Witness.plan n)) + amount n (fun _ _ _ _ => 0) ≤
      amount n (actual n (BandRepair.repaired n)) := by
    apply amount_pair
    intro v s t x z
    rw [Witness.matches_plan n hn v s t x z.1 z.2.1 z.2.2]
    exact Nat.le_refl _
  omega

theorem same_seams (n m : Nat) (hn : 20*m+40 ≤ n) :
    seams n (board n m) = seams n (BandRepair.repaired n) := by
  have eq := board_count n m hn
  rw [partition n (by omega) _ (board_legal n m hn),
      partition n (by omega) _ (BandRepair.repaired_legal n (by omega)),
      arm_population n m hn,base_arms n (by omega),same_core n m hn] at eq
  omega

theorem net_identity (n m : Nat) (hn : 20*m+40 ≤ n) :
    over n (board n m) + under n (BandRepair.repaired n) =
    under n (board n m) + over n (BandRepair.repaired n) := by
  have a := seam_balance n (board n m)
  rw [same_boundary n m hn 0 (.inl rfl),same_boundary n m hn _ (.inr rfl),same_seams n m hn] at a
  have := seam_balance n (BandRepair.repaired n)
  omega

theorem net_bound (n m : Nat) (hn : 20*m+40 ≤ n) :
    over n (board n m) ≤ under n (board n m) + 52 := by
  have a := breaks_le n (by omega) _ (BandRepair.repaired_legal n (by omega)) (Witness.plan n)
  rw [repaired_distance n (by omega)] at a
  have := over_legal n (by omega) _ (BandRepair.repaired_legal n (by omega))
  have := net_identity n m hn
  omega

end GuardStrips.Arms.SeamSwitch
