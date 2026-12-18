import GuardStrips.SeamSwitchModel
import GuardStrips.SeamSwitchFrame
import GuardStrips.BandOver

/-! Each switched seam produces two equal and opposite local
Bellman errors. They cannot cancel before taking the two positive
parts separately. The two numerical claims here are kernel checks,
including the lookups in the V5 potential. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings Band
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private def LocalFrame (n a : Nat) : Prop :=
  ∀ i j, 10*a+5 ≤ i → 10*a+5 ≤ j → i ≤ 10*a+23 → j ≤ 10*a+23 →
    (i < 10*a+20 ∨ j < 10*a+20) →
    BandRepair.repaired n i j = Diagonal.corner false 0 (i-10*a) (j-10*a)

private def wordBit (r i : Nat) : Nat :=
  let z := Diagonal.corner false 0 (r+(i-4)) (r+(4-i))
  if i=0 ∧ (r=11 ∨ r=12) then 1-z else z

private def word (r : Nat) : M :=
  let bits := (List.range 9).map fun i => decide (wordBit r i = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat,by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

private theorem bit_value {n a m r i : Nat} (ha : a<m) (h : LocalFrame n a)
    (lo : 5 ≤ r) (hi : r ≤ 16) (size : i < 9) :
    Band.view n (board n m) false false (10*a+r) i = wordBit r i := by
  let x := 10*a+r+(i-4)
  let y := 10*a+r+(4-i)
  have old : BandRepair.repaired n x y =
      Diagonal.corner false 0 (r+(i-4)) (r+(4-i)) := by
    unfold x y
    rw [h _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> omega
  change board n m x y = _
  unfold wordBit
  dsimp only
  split
  · rename_i e
    have z : Switch.flip (cx a) (cy a) x y := by
      unfold Switch.flip cx cy x y
      omega
    rw [flipped ha z,old]
  · rename_i e
    have z (b : Nat) (_ : b<m) : ¬Switch.flip (cx b) (cy b) x y := by
      unfold Switch.flip cx cy x y
      omega
    rw [unchanged z,old]

private theorem trace_value {n a m : Nat} (ha : a<m) (h : LocalFrame n a)
    (r : Nat) (lo : 5 ≤ r) (hi : r ≤ 16) :
    trace n (board n m) false false (10*a+r) = word r := by
  have bits : ((List.range 9).map fun i =>
      decide (Band.view n (board n m) false false (10*a+r) i = 1)) =
      ((List.range 9).map fun i => decide (wordBit r i = 1)) := by
    apply List.map_congr_left
    intro i hi'
    rw [bit_value ha h lo hi (List.mem_range.mp hi')]
  apply Fin.ext
  exact congrArg (fun bs : List Bool => (BitVec.ofBoolListLE bs).toNat) bits

private theorem identities :
    phi (word 5) (word 6) = 0 ∧ phi (word 10) (word 11) = 0 ∧
    phi (word 15) (word 16) = 0 ∧
    mass (word 5) (word 6) (word 7) (word 8) (word 9) = 28 ∧
    mass (word 10) (word 11) (word 12) (word 13) (word 14) = 25 := by
  decide +kernel

private theorem two_steps {n a m : Nat} (ha : a<m) (h : LocalFrame n a) :
    let u := trace n (board n m) false false
    stepCost u (10*a+5) = allowance u (10*a+5)+3 ∧
    allowance u (10*a+10) = stepCost u (10*a+10)+3 := by
  obtain ⟨u,v,w,s,t⟩ := identities
  have eq := trace_value ha h
  dsimp only
  simp only [stepCost,allowance,potential,Nat.add_assoc]
  rw [eq 5 (by decide) (by decide),eq 6 (by decide) (by decide),
    eq 7 (by decide) (by decide),eq 8 (by decide) (by decide),
    eq 9 (by decide) (by decide),eq 10 (by decide) (by decide),
    eq 11 (by decide) (by decide),eq 12 (by decide) (by decide),
    eq 13 (by decide) (by decide),eq 14 (by decide) (by decide),
    eq 15 (by decide) (by decide),eq 16 (by decide) (by decide)]
  rw [u,v,w,s,t]
  exact ⟨rfl,rfl⟩

private theorem local_break (n m : Nat) (hn : 20*m+40 ≤ n) (a : Nat) (ha : a<m) :
    blockOK (trace n (board n m) false false) (10*a+5) = false := by
  have eq := trace_value (n:=n) ha (fun i j => nw n a i j (by omega))
  simp only [blockOK,Nat.add_assoc]
  rw [eq 5 (by decide) (by decide),eq 6 (by decide) (by decide),
    eq 7 (by decide) (by decide),eq 8 (by decide) (by decide),
    eq 9 (by decide) (by decide),eq 10 (by decide) (by decide),
    eq 11 (by decide) (by decide)]
  decide +kernel

private theorem orbit (u : Trace) (m : Nat)
    (step : ∀ a, a<m →
      stepCost u (10*a+5) = allowance u (10*a+5)+3 ∧
      allowance u (10*a+10) = stepCost u (10*a+10)+3)
    (lost : ∀ a, a<m → blockOK u (10*a+5) = false)
    (a q k : Nat) (ha : a+q ≤ m) (hk : 2*q ≤ k) :
    3*q ≤ overTrace u (10*a+5) k ∧ 3*q ≤ underTrace u (10*a+5) k ∧ q ≤ faults u (10*a+5) k := by
  induction q generalizing a k with
  | zero => simp
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨p,r⟩ := step a (by omega)
        obtain ⟨l,h,b⟩ := ih (a+1) k (by omega) (by omega)
        rw [overTrace,overTrace,underTrace,underTrace,faults,lost a (by omega),
          ite_eq_right (by decide),faults,
          show 10*a+5+5=10*a+10 by omega,show 10*a+10+5=10*(a+1)+5 by omega]
        split <;> omega

/-- Exact local cancellation at every selected cross. -/
theorem local_flux (n m : Nat) (hn : 20*m+40 ≤ n) (a : Nat) (ha : a<m) :
    let u := trace n (board n m) false false
    stepCost u (10*a+5) = allowance u (10*a+5)+3 ∧
    allowance u (10*a+10) = stepCost u (10*a+10)+3 :=
  two_steps ha (fun i j => nw n a i j (by omega))

/-- The switched NW seam alone supports the two linear lower bounds. -/
theorem seam_flux (n m : Nat) (hn : 20*m+40 ≤ n) :
    3*m ≤ over n (board n m) ∧ 3*m ≤ under n (board n m) ∧ m ≤ breaks n (board n m) := by
  let u := trace n (board n m) false false
  have hk : 2*m+1 ≤ blocks n := by unfold blocks; omega
  have h := orbit u m (local_flux n m hn) (local_break n m hn) 0 m (blocks n-1) (by omega) (by omega)
  have uc : 3*m ≤ overTrace u 0 (blocks n) ∧ 3*m ≤ underTrace u 0 (blocks n) ∧
      m ≤ faults u 0 (blocks n) := by
    rw [show blocks n = blocks n-1+1 by omega,overTrace,underTrace,faults]
    simp only [Nat.mul_zero,Nat.zero_add] at *
    split <;> omega
  unfold u at uc
  simp only [over,under,breaks,four]
  omega

theorem over_linear (n m : Nat) (hn : 20*m+40 ≤ n) : 3*m ≤ over n (board n m) :=
  (seam_flux n m hn).1

theorem under_linear (n m : Nat) (hn : 20*m+40 ≤ n) : 3*m ≤ under n (board n m) :=
  (seam_flux n m hn).2.1

end GuardStrips.Arms.SeamSwitch
