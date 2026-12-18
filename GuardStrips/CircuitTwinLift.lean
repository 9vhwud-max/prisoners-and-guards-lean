import GuardStrips.CircuitTwinModel

/-! # Reduction of the 13 by 13 certificate to ten phases and nineteen gaps -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2000000

private theorem far (a b c : Nat) (h : a+5≤b) (l : a+5≤c) (e : b%2=c%2) :
    template a b = template a c ∧ template b a = template c a := by
  have sb : Diagonal.stripe a b = Diagonal.stripe a c := by
    unfold Diagonal.stripe
    split
    · rfl
    split
    · rfl
    omega
  exact ⟨by rw [Wing.left_stripe a b (by omega),Wing.left_stripe a c (by omega),sb],
    by rw [Wing.right_stripe b a (by omega),Wing.right_stripe c a (by omega),sb]⟩

private theorem pair (G : Bool → Field → Bool)
    (tab : ∀ i : Fin 10, ∀ j : Fin 19,
      G true (sample (10+i.val,10+i.val+j.val)) = true ∧
      (j.val ≤ 4 → G true (sample (10+i.val+j.val,10+i.val)) = true) ∧
      (4 ≤ j.val → G false (sample (10+i.val+j.val,10+i.val)) = true))
    (x d : Nat) (lo : 12 ≤ x) :
    G true (sample (x,x+d)) = true ∧
    (d ≤ 4 → G true (sample (x+d,x)) = true) ∧
    (4 ≤ d → G false (sample (x+d,x)) = true) := by
  let a := 10+x%10
  let b := if d≤16 then d else 17+(d+1)%2
  let k := x/10-1
  have eq (i j : Nat) (hi : i≤12) (hj : j≤12) :
      template (x+i-6) (x+d+j-6) = template (a+i-6) (a+b+j-6) ∧
      template (x+d+j-6) (x+i-6) = template (a+b+j-6) (a+i-6) := by
    have e : x=a+10*k := by unfold a k;omega
    rw [show x+i-6=a+i-6+10*k by unfold a at *;omega,
      show x+d+j-6=a+d+j-6+10*k by unfold a at *;omega,template_period,template_period]
    unfold b
    split
    · exact ⟨rfl,rfl⟩
    exact far _ _ _ (by omega) (by omega) (by omega)
  have l : sample (x,x+d) = sample (a,a+b) := by
    funext i j
    simp only [sample]
    split
    · rename_i h
      exact (eq i j h.1 h.2).1
    rfl
  have r : sample (x+d,x) = sample (a+b,a) := by
    funext i j
    simp only [sample]
    split
    · rename_i h
      exact (eq j i h.2 h.1).2
    rfl
  rw [l,r]
  have t := tab ⟨x%10,by omega⟩ ⟨b,by unfold b;split <;> omega⟩
  exact ⟨t.1,fun z => t.2.1 (show b≤4 by unfold b;split <;> omega),
    fun z => t.2.2 (show 4≤b by unfold b;split <;> omega)⟩

theorem lift (G : Bool → Field → Bool)
    (tab : ∀ i : Fin 10, ∀ j : Fin 19,
      G true (sample (10+i.val,10+i.val+j.val)) = true ∧
      (j.val ≤ 4 → G true (sample (10+i.val+j.val,10+i.val)) = true) ∧
      (4 ≤ j.val → G false (sample (10+i.val+j.val,10+i.val)) = true))
    (left : Bool) (q : Point) (h : 12≤q.1) (k : 12≤q.2)
    (cut : if left then q.1 ≤ q.2+4 else q.2+4 ≤ q.1) :
    G left (sample q) = true := by
  obtain ⟨x,y⟩ := q
  rcases Nat.le_total x y with u|u
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    have z : left = true := by split at cut <;> first | assumption | simp only at cut;omega
    rw [z]
    exact (pair G tab x d h).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
  have t := pair G tab y d k
  cases left <;> simp at cut
  · exact t.2.2 (by omega)
  · exact t.2.1 (by omega)

end GuardStrips.SquareHall.RigidCut.Cost.Twin
