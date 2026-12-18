import GuardStrips.FoldFormula

/-! # At least four fixed template occupants in every closed king window

For centre offsets through six, check both signs and every phase.
Farther out the entire window lies in one stripe; only the parity of
the larger coordinate matters there. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private def mass (x y : Nat) :=
  around (fun i j => template (x+i-1) (y+j-1)) + template x y

private theorem agree {x y u v : Nat}
    (h : ∀ i j, i ≤ 2 → j ≤ 2 →
      template (x+i-1) (y+j-1) = template (u+i-1) (v+j-1)) : mass x y = mass u v := by
  have centre : template x y = template u v := h 1 1 (by decide) (by decide)
  dsimp only [mass,around]
  rw [h 0 0 (by decide) (by decide),h 1 0 (by decide) (by decide),
    h 2 0 (by decide) (by decide),h 0 1 (by decide) (by decide),
    h 2 1 (by decide) (by decide),h 0 2 (by decide) (by decide),
    h 1 2 (by decide) (by decide),h 2 2 (by decide) (by decide),centre]

private theorem periodic {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (k : Nat) :
    mass (x+10*k) (y+10*k) = mass x y := by
  apply agree
  intro i j _ _
  rw [show x+10*k+i-1=x+i-1+10*k by omega,show y+10*k+j-1=y+j-1+10*k by omega,
    template_period]

private theorem far {a b c : Nat} (ab : a+4 < b) (ac : a+4 < c) (par : b%2=c%2) :
    template a b = template a c ∧ template b a = template c a := by
  have same : Diagonal.stripe a b = Diagonal.stripe a c := by
    unfold Diagonal.stripe
    split
    · rfl
    split
    · rfl
    omega
  simp [template,Diagonal.corner,Nat.not_le.mpr ab,Nat.not_le.mpr ac,
    Nat.min_eq_left (show a ≤ b by omega),Nat.min_eq_left (show a ≤ c by omega),
    Nat.min_eq_right (show a ≤ b by omega),Nat.min_eq_right (show a ≤ c by omega),
    Nat.max_eq_left (show a ≤ b by omega),Nat.max_eq_left (show a ≤ c by omega),
    Nat.max_eq_right (show a ≤ b by omega),Nat.max_eq_right (show a ≤ c by omega),same]

private theorem finite_floor : ∀ t d : Fin 10,
    4 ≤ mass (10+t.val) (10+t.val+d.val) ∧
    4 ≤ mass (10+t.val+d.val) (10+t.val) := by decide +kernel

private theorem pair (x d : Nat) (hx : 1 ≤ x) :
    4 ≤ mass x (x+d) ∧ 4 ≤ mass (x+d) x := by
  let u := 10+x%10
  let k := x/10
  have eu : u+10*k=x+10 := by unfold u k;omega
  have ed : u+d+10*k=x+d+10 := by omega
  have lo : 1 ≤ u := by unfold u;omega
  rw [← periodic hx (show 1 ≤ x+d by omega) 1,← periodic (show 1 ≤ x+d by omega) hx 1,
    show 10*1=10 by rfl,← eu,← ed,periodic lo (by omega),periodic (by omega) lo]
  by_cases h : d ≤ 6
  · exact finite_floor ⟨x%10,by omega⟩ ⟨d,by omega⟩
  have p : mass u (u+d) = mass u (u+(8+d%2)) := by
    apply agree
    intro i j hi hj
    exact (far (by omega) (by omega) (by omega)).1
  have q : mass (u+d) u = mass (u+(8+d%2)) u := by
    apply agree
    intro i j hi hj
    exact (far (by omega) (by omega) (by omega)).2
  rw [p,q]
  exact finite_floor ⟨x%10,by omega⟩ ⟨8+d%2,by omega⟩

theorem floor_four (z : Point) (hx : 1 ≤ z.1) (hy : 1 ≤ z.2) :
    4 ≤ around (fun i j => template (z.1+i-1) (z.2+j-1)) + template z.1 z.2 := by
  change 4 ≤ mass z.1 z.2
  rcases Nat.le_total z.1 z.2 with a|a
  · simpa only [Nat.add_sub_of_le a] using (pair z.1 (z.2-z.1) hx).1
  · simpa only [Nat.add_sub_of_le a] using (pair z.2 (z.1-z.2) hy).2

end GuardStrips.SquareHall.Fold
