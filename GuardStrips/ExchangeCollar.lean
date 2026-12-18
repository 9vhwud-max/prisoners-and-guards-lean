import GuardStrips.ExchangeCut
import GuardStrips.ZeroNet

/-! A fixed-width certificate for signed compensation. Only the first
eight positions at both ends of each arm matter, independently of n.
Use the second four to cap the cost of restoring the first four. -/
namespace GuardStrips.Arms.Exchange
open Rings Band

def face (n : Nat) : Mask := fun _ _ t x => decide (rim n t x)
def shield (n : Nat) : Mask := fun _ _ t x => decide (x ≤ t+12 ∨ n ≤ x+t+13)

theorem face_safe (n : Nat) (f : Field) (p : Plan) : Covers n f p (face n) (shield n) := by
  intro v h t x u y _ _ _ _ _ _ a _
  have r : rim n t x := by
    by_cases e : rim n t x
    · exact e
    simp [gain,face,e] at a
  unfold rim at r
  simp only [shield,decide_eq_true_eq]
  omega

/-- Exactly the graft-only occupants at offsets 9..12, after clearing.
The first four cannot contribute, as the graft uses the intersection. -/
def shoulder (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if (x ≤ t+12 ∨ n ≤ x+t+13) ∧ ¬rim n t x ∧ t+1 ≠ 5*blocks n then
    actual n f v h t x - target p v h t x
  else 0

theorem shoulder_eq (n : Nat) (f : Field) (p : Plan) (v h : Bool) (t x : Nat)
    (z : zone n t x) :
    loss n f p (shield n) v h t x = shoulder n f p v h t x := by
  simp only [loss,shield,decide_eq_true_eq,graft,z,ite_true,shoulder]
  by_cases b : x ≤ t+12 ∨ n ≤ x+t+13 <;> by_cases e : rim n t x <;>
    by_cases q : t+1 = 5*blocks n <;> simp [b,e,q] <;> omega

theorem face_credit (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    amount n (missing n f p) ≤ amount n (shoulder n f p) + credits n f p := by
  have a : amount n (missing n f p) ≤ amount n (gain n f p (face n)) := by
    apply exchange_mono
    intro v h t x z
    simp only [missing,gain,face,decide_eq_true_eq,graft,z,ite_true]
    split <;> first | omega | split <;> omega
  have b := credit_cut hn ok (face_safe n f p)
  have c : amount n (loss n f p (shield n)) ≤ amount n (shoulder n f p) :=
    exchange_mono _ _ _ fun v h t x z => Nat.le_of_eq (shoulder_eq n f p v h t x z)
  omega

def rebate : Cost := fun n f p => amount n (missing n f p) - amount n (shoulder n f p)

def localDebt : Cost := fun n f p =>
  over n f + 2*amount n (extra n f p) - (under n f + 2*rebate n f p)

theorem local_controls (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    debt n f p ≤ localDebt n f p ∧ localDebt n f p ≤ 52 + 26*edgeDistance n f p := by
  have := face_credit n hn f ok p
  have := edge_breaks n hn f ok p
  have := over_legal n hn f ok
  unfold debt localDebt rebate edgeDistance
  omega

/-- Test on the nine-bit seam traces and the adjacent eight-site collars. -/
theorem local_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f ≤ 6*n^2+2*n+1076+5*localDebt n f p := by
  have := debt_bound n hn f ok p
  have := local_controls n hn f ok p
  omega

theorem repaired_zero (n : Nat) (hn : 20 ≤ n) :
    localDebt n (BandRepair.repaired n) (Witness.plan n) = 0 := by
  have e := edge_includes n _ _ hn (BandRepair.repaired_legal n hn) (repaired_distance n hn)
  unfold edgeDistance at e
  unfold localDebt
  rw [repaired_no_over n hn]
  omega

theorem local_maximum (n r : Nat) (hn : 20 ≤ n) :
    ∃ s, BestAt localDebt n r s ∧ 3*n^2+n ≤ 5*s+34 ∧
      10*s ≤ 6*n^2+2*n+1076+5*r := by
  have ub := (exact_square n (by omega)).1
  have ok := BandRepair.repaired_legal n hn
  obtain ⟨s,hit,H⟩ := greatest (fun s => ∃ g q, legal n g ∧ localDebt n g q ≤ r ∧ total n g = s)
    (Digits.square n) ⟨_,ub _ ok,_,_,ok,by rw [repaired_zero n hn]; omega,rfl⟩
  have b : BestAt localDebt n r s := ⟨hit,fun g q h c => H _ (ub g h) ⟨g,q,h,c,rfl⟩⟩
  have low := b.2 _ _ ok (show localDebt n _ (Witness.plan n) ≤ r by rw [repaired_zero n hn]; omega)
  have := BandRepair.repaired_count n hn
  have := Corner.adjustment_le n
  obtain ⟨g,q,hg,c,e⟩ := hit
  have := local_bound n hn g hg q
  exact ⟨s,b,by omega,by omega⟩

theorem local_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt localDebt n (r n) (S n)) ∧ Fifth S := by
  have ex (n : Nat) : ∃ s, 20 ≤ n → BestAt localDebt n (r n) s ∧
      3*n^2+n ≤ 5*s+34 ∧ 10*s ≤ 6*n^2+2*n+1076+5*r n := by
    by_cases h : 20 ≤ n
    · obtain ⟨s,hs⟩ := local_maximum n (r n) h
      exact ⟨s,fun _ => hs⟩
    exact ⟨0,fun hn => False.elim (h hn)⟩
  let S n := Classical.choose (ex n)
  have h (n : Nat) := Classical.choose_spec (ex n)
  refine ⟨S,fun n hn => (h n hn).1,fifth_squeeze _ _ hr 538 3 ?_⟩
  intro n hn
  have a := (h n hn).2
  unfold S
  omega

theorem fifth_from_local (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (near : Small (fun n => Digits.square n - total n (F n)))
    (certificate : Small (fun n => localDebt n (F n) (p n))) :
    Fifth Digits.square := by
  apply (optimal_iff F p ok near).mpr
  exact small_dom certificate 0 1 (fun n hn => by
    simpa using (local_controls n hn _ (ok n hn) (p n)).1)

end GuardStrips.Arms.Exchange
