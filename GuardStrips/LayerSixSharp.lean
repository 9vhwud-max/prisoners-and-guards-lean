import GuardStrips.LayerSix
import GuardStrips.LayerDual

/-! # The four-request and six-incidence thresholds are attained

The lower bound is universal for legal NW-supported edits. The four
requests of the chain have no fractional allocation, so in particular
no exact split. Applying the two bounds to a shortest witness forces
equality, without requiring a search for shortest paths. -/
namespace GuardStrips.SquareHall.Layer.Chain
open Rings Hall RigidCut.FoldExample Wall

theorem sharp :
    (∀ n, 20 ≤ n → ∀ f, legal n f →
      (∀ r ∈ changeSet n f (reference n), NW n r) →
      (¬ ∃ bs, Split (plus n f) (minus n f) bs) → 4 ≤ (plus n f).length) ∧
    (let f := board chain
     legal 120 f ∧ (∀ r ∈ changeSet 120 f (reference 120), NW 120 r) ∧
     (plus 120 f).length = 4 ∧ (¬ ∃ bs, Split (plus 120 f) (minus 120 f) bs) ∧
     ∃ p ∈ plus 120 f, ∃ q ∈ plus 120 f,
       close q (p.1+10,p.2+10) ∧ Walk 120 f p q 6 ∧ (∀ j, Walk 120 f p q j → 6 ≤ j)) := by
  have no : ¬ ∃ bs, Split (plus 120 (board chain)) (minus 120 (board chain)) bs := by
    rw [original.add,original.del]
    rintro ⟨bs,h⟩
    exact no_split bs h
  have size : (plus 120 (board chain)).length = 4 := by rw [original.add]; rfl
  refine ⟨fun _ hn _ ok s => four_requests hn ok s,original.legal,original.nw,size,no,?_⟩
  obtain ⟨p,mp,q,mq,t,k,ht,c,a,h,_,l,v,b⟩ :=
    obstruction_six (by decide) original.legal original.nw no
  have := count_le (plus 120 (board chain)) (Linked 120 (board chain) p)
  have ek : k=6 := by omega
  have et : t=1 := by omega
  subst k t
  exact ⟨p,mp,q,mq,c,a,h⟩

end GuardStrips.SquareHall.Layer.Chain
