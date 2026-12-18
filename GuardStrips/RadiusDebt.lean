import GuardStrips.RadiusHall

/-!
# A radius hierarchy of signed compensation tests

Increasing the radius can only decrease the test cost. On a
near-optimal sequence, the exact extra asymptotic price of localizing
the global test is the defect that remains outside the collar.
-/
namespace GuardStrips.Arms.Exchange
open Rings Band

noncomputable def radiusDebt (r : Nat) : Cost := fun n f p =>
  over n f + 2*amount n (extra n f p) - (under n f + 2*localDefect n f p r)

theorem radius_antitone (n : Nat) (f : Field) (p : Plan) {r s : Nat} (h : r ≤ s) :
    radiusDebt s n f p ≤ radiusDebt r n f p := by
  have := radius_mono n f p h
  unfold radiusDebt
  omega

theorem radius_controls (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) (hr : 8 ≤ r) :
    debt n f p ≤ radiusDebt r n f p ∧ radiusDebt r n f p ≤ localDebt n f p := by
  have := radius_upper n hn f ok p r
  have := rebate_le_radius n hn f ok p r hr
  unfold debt radiusDebt localDebt
  omega

theorem radius_decomposition (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) :
    debt n f p ≤ radiusDebt r n f p ∧
    radiusDebt r n f p ≤ debt n f p + 2*(credits n f p - localDefect n f p r) ∧
    debt n f p + 2*(credits n f p - localDefect n f p r) ≤
      radiusDebt r n f p + 228 + 2*(Digits.square n - total n f) := by
  have := radius_upper n hn f ok p r
  have := two_sided n hn f ok p
  have := Corner.linear_surplus n hn
  unfold debt radiusDebt
  omega

theorem radius_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) :
    10*total n f ≤ 6*n^2+2*n+1076+5*radiusDebt r n f p := by
  have := debt_bound n hn f ok p
  have := (radius_decomposition n hn f ok p r).1
  omega

theorem fifth_from_radius (r : Nat → Nat) (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (near : Small (fun n => Digits.square n - total n (F n)))
    (certificate : Small (fun n => radiusDebt (r n) n (F n) (p n))) :
    Fifth Digits.square := by
  apply (optimal_iff F p ok near).mpr
  exact small_dom certificate 0 1 (fun n hn => by
    simpa using (radius_decomposition n hn _ (ok n hn) (p n) (r n)).1)

theorem radius_iff (r : Nat → Nat) (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (near : Small (fun n => Digits.square n - total n (F n))) :
    Small (fun n => radiusDebt (r n) n (F n) (p n)) ↔
      Fifth Digits.square ∧
      Small (fun n => credits n (F n) (p n) - localDefect n (F n) (p n) (r n)) := by
  constructor
  · intro cert
    refine ⟨fifth_from_radius r F p ok near cert,small_dom (add_small cert near) 114 1 ?_⟩
    intro n hn
    have := (radius_decomposition n hn _ (ok n hn) (p n) (r n)).2.2
    omega
  · rintro ⟨fifth,rest⟩
    refine small_dom (add_small ((optimal_iff F p ok near).mp fifth) rest) 0 2 ?_
    intro n hn
    have := (radius_decomposition n hn _ (ok n hn) (p n) (r n)).2.1
    omega

theorem radius_repaired_zero (n : Nat) (hn : 20 ≤ n) (r : Nat) :
    radiusDebt r n (BandRepair.repaired n) (Witness.plan n) = 0 := by
  have e := edge_includes n _ _ hn (BandRepair.repaired_legal n hn) (repaired_distance n hn)
  unfold edgeDistance at e
  unfold radiusDebt
  rw [repaired_no_over n hn]
  omega

theorem radius_maximum (n r d : Nat) (hn : 20 ≤ n) :
    ∃ s, BestAt (radiusDebt r) n d s ∧ 3*n^2+n ≤ 5*s+34 ∧
      10*s ≤ 6*n^2+2*n+1076+5*d := by
  have ub := (exact_square n (by omega)).1
  have ok := BandRepair.repaired_legal n hn
  have z := radius_repaired_zero n hn r
  obtain ⟨s,hit,H⟩ := greatest (fun s => ∃ g q, legal n g ∧ radiusDebt r n g q ≤ d ∧ total n g = s)
    (Digits.square n) ⟨_,ub _ ok,_,Witness.plan n,ok,by omega,rfl⟩
  have b : BestAt (radiusDebt r) n d s := ⟨hit,fun g q h c => H _ (ub g h) ⟨g,q,h,c,rfl⟩⟩
  have low := b.2 _ (Witness.plan n) ok (by omega)
  have := BandRepair.repaired_count n hn
  have := Corner.adjustment_le n
  obtain ⟨g,q,hg,c,e⟩ := hit
  have := radius_bound n hn g hg q r
  exact ⟨s,b,by omega,by omega⟩

theorem radius_fifth (r d : Nat → Nat) (hd : Small d) :
    ∃ S, (∀ n, 20 ≤ n → BestAt (radiusDebt (r n)) n (d n) (S n)) ∧ Fifth S := by
  have ex (n : Nat) : ∃ s, 20 ≤ n → BestAt (radiusDebt (r n)) n (d n) s ∧
      3*n^2+n ≤ 5*s+34 ∧ 10*s ≤ 6*n^2+2*n+1076+5*d n := by
    by_cases h : 20 ≤ n
    · obtain ⟨s,hs⟩ := radius_maximum n (r n) (d n) h
      exact ⟨s,fun _ => hs⟩
    exact ⟨0,fun hn => False.elim (h hn)⟩
  let S n := Classical.choose (ex n)
  have h (n : Nat) := Classical.choose_spec (ex n)
  refine ⟨S,fun n hn => (h n hn).1,fifth_squeeze _ _ hd 538 3 ?_⟩
  intro n hn
  have a := (h n hn).2
  unfold S
  omega

end GuardStrips.Arms.Exchange
