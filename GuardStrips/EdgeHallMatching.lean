import GuardStrips.CylinderHallPairs
import GuardStrips.RadiusHall
import GuardStrips.EdgeHall

/-! # An unavoidable linear matching in the V7 edge switches

The removed full-row site at offset seven is a requested hole. The
inserted empty-row site at offset nine survives grafting and can absorb
it. This works independently of the plan, even at radius seven.
-/

namespace GuardStrips.Arms.EdgeSwitch
open Band Exchange

private def removed (i : Nat) : Site := (false,false,10*i+7,10*i+14)
private def inserted (i : Nat) : Site := (false,false,10*i+6,10*i+15)

private theorem switched_pair (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) (r : Nat)
    (hr : 7 ≤ r) (i : Nat) (hi : i < m) :
    removed i ∈ localHoles n (board n m) p r ∧
    inserted i ∈ surplus n (board n m) p ∧ conflict (removed i) (inserted i) := by
  have z : zone n (10*i+7) (10*i+14) := by unfold zone blocks; omega
  have w : zone n (10*i+6) (10*i+15) := by unfold zone blocks; omega
  have d : edited m false false (10*i+7) (10*i+14) := by
    refine ⟨rfl,rfl,by omega,Or.inr (Or.inr ⟨by omega,by omega⟩)⟩
  have e : edited m false false (10*i+6) (10*i+15) := by
    exact ⟨rfl,rfl,by omega,Or.inr (Or.inl ⟨by omega,Or.inr (by omega)⟩)⟩
  obtain ⟨a,b⟩ := inside hn d p
  obtain ⟨c,f⟩ := inside hn e p
  simp only [removed,inserted,localHoles_mem,holes_mem,surplus_mem,conflict,gap]
  refine ⟨⟨⟨z,?_⟩,by omega⟩,⟨w,?_⟩,trivial,trivial,by omega,by omega,by omega,by omega⟩
  · rw [graft,ite_eq_left z,ite_eq_right (by unfold blocks; omega),
      ite_eq_left (by unfold rim; omega),a,b]
    split <;> omega
  · rw [graft,ite_eq_left w,ite_eq_right (by unfold blocks; omega),
      ite_eq_right (by unfold rim; omega),c,f]
    split <;> omega

/-- The matching cardinality is at least m in every schedule. -/
theorem local_pairs (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) (r : Nat) (hr : 7 ≤ r) :
    m + localDefect n (board n m) p r ≤ (localHoles n (board n m) p r).length := by
  refine Hall.disjoint_edges m removed inserted ?_ ?_ (switched_pair n m hn p r hr)
  · intro i j eq
    simp only [removed,Prod.mk.injEq] at eq
    omega
  · intro i j eq
    simp only [inserted,Prod.mk.injEq] at eq
    omega

/-- In the canonical plan these pairs use the entire surplus shore. -/
theorem local_pairs_exact (n m : Nat) (hn : 20*m+20 ≤ n) (r : Nat) (hr : 7 ≤ r) :
    m + localDefect n (board n m) (Witness.plan n) r =
      (localHoles n (board n m) (Witness.plan n) r).length := by
  apply Nat.le_antisymm (local_pairs n m hn _ r hr)
  have eq := loss_all n m hn
  have filt (xs : List Site) : xs.filter (selected allSites) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [← surplus_count n (by omega) _ (board_legal n m hn),filt] at eq
  have h := radius_lower n (board n m) (Witness.plan n) r
  rwa [eq] at h

end GuardStrips.Arms.EdgeSwitch
