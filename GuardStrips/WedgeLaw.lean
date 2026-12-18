import GuardStrips.WedgeModel
import GuardStrips.WedgeLocal

/-!
# Legal grafts into a periodic stripe

At an occupied centre at depth t, if any of its nine sites exceeds
the stripe, that site is strictly beyond the four-cell rim. Hence the
centre is two cells inside the trapezoid laterally. The only remaining
possibility for a transition is the last row, which was emptied. It
follows that the whole occupied window is bounded by one of the two
legal windows, including at the horizontal wrap.
-/
namespace GuardStrips.Arms
open Rings Band

variable {n t j u d : Nat} {f : Field} {p : Plan} {v h : Bool}

private theorem stripe_mod (p : Plan) (v h : Bool) (n t j : Nat) :
    target p v h t (j%(2*n)) = target p v h t j := by
  have eq (k : Nat) : (j%(2*n)+k)%2 = (j+k)%2 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd j (Nat.dvd_mul_right 2 n), ← Nat.add_mod]
  simp only [target,Diagonal.stripe,Nat.add_left_comm 1,eq]

/-- A point strictly beyond both rim intervals, in a three-column
window starting at j, cannot have crossed the wrap. -/
private theorem nowrap (hn : 20 ≤ n) (hd : d ≤ 2) (lo : 2 ≤ (j+d)%(2*n)) :
    (j+d)%(2*n) = j%(2*n)+d := by
  have m := Nat.mod_lt j (show 0 < 2*n by omega)
  rw [← Nat.mod_add_mod] at lo ⊢
  by_cases lt : j%(2*n)+d < 2*n
  · exact Nat.mod_eq_of_lt lt
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at lo
  omega

private def deep (n t j : Nat) : Prop :=
  t+1 < 5*blocks n ∧ t+7 ≤ j%(2*n)+1 ∧ j%(2*n)+1+t+7 < n

private theorem deep_of_beyond (hn : 20 ≤ n)
    (occ : hybrid n f p v h t (j+1) = 1)
    (hu : u ≤ t+1) (ht : t ≤ u+1) (hd : d ≤ 2)
    (beyond : target p v h u (j+d) < hybrid n f p v h u (j+d)) : deep n t j := by
  rw [← stripe_mod p v h n u (j+d),hybrid,graft] at beyond
  have wide : u+1 < 5*blocks n ∧ u+8 < (j+d)%(2*n) ∧ (j+d)%(2*n)+u+9 < n := by
    split at beyond
    · rename_i z
      unfold zone at z
      split at beyond
      · omega
      split at beyond
      · omega
      rename_i outside
      unfold rim at outside
      omega
    · omega
  rw [nowrap hn hd (by omega)] at wide
  unfold deep
  by_cases last : t+1 = 5*blocks n
  · have inside : zone n t (j%(2*n)+1) := by unfold zone; omega
    have m : (j+1)%(2*n) = j%(2*n)+1 := by
      rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
    rw [hybrid,m,graft,ite_eq_left inside,ite_eq_left last] at occ
    contradiction
  omega

private theorem actual_window (inside : deep n t j) (hu : u ≤ t+1) (ht : t ≤ u+1)
    (d : Nat) (hd : d ≤ 2) :
    hybrid n f p v h u (j+d) ≤ actual n f v h u (j%(2*n)+d) := by
  unfold deep at inside
  have m : (j+d)%(2*n) = j%(2*n)+d := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
  have z : zone n u (j%(2*n)+d) := by unfold zone; omega
  rw [hybrid,m,graft,ite_eq_left z]
  split
  · omega
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

private theorem target_window (hn : 20 ≤ n) (occ : hybrid n f p v h t (j+1) = 1)
    (outside : ¬deep n t j) (hu : u ≤ t+1) (ht : t ≤ u+1) (d : Nat) (hd : d ≤ 2) :
    hybrid n f p v h u (j+d) ≤ target p v h u (j+d) := by
  apply Classical.byContradiction
  intro fail
  exact outside (deep_of_beyond hn occ hu ht hd (by omega))

private theorem compare_triple {F G : Rigid.Grid} {a b : Nat}
    (le : ∀ d, d ≤ 2 → F u (a+d) ≤ G u (b+d)) :
    Rigid.triple F u a ≤ Rigid.triple G u b := by
  exact Nat.add_le_add (Nat.add_le_add (le 0 (by decide)) (le 1 (by decide))) (le 2 (by decide))

theorem hybrid_cylinder (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) :
    Rigid.Cylinder (hybrid n f p v h) (5*blocks n+3) (2*n) := by
  have cy := target_cylinder p v h (blocks n) n
  have room : 10*blocks n + 20 ≤ n := by unfold blocks; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t j
    rw [hybrid,graft]
    split
    · rename_i z
      unfold zone at z
      have old := actual_bin ok v h t (j%(2*n)) (by omega) (by omega)
      split
      · omega
      split <;> omega
    · exact cy.bin _ _
  · intro t j
    simp [hybrid]
  · intro j occ
    by_cases inside : deep n 0 j
    · have le (u : Nat) (hu : u≤1) := actual_window (p:=p) (v:=v) (h:=h) (f:=f)
        inside (u:=u) hu (by omega)
      have m := le 0 (by decide) 1 (by decide)
      have x : j%(2*n)+2 < n := by unfold deep at inside; omega
      have y := actual_bin ok v h 0 (j%(2*n)+1) (by omega) (by omega)
      have z := actual_top ok v h (j%(2*n)) x (by omega)
      exact Nat.le_trans (Nat.add_le_add (compare_triple (le 0 (by decide)))
        (compare_triple (le 1 (by decide)))) z
    · have le (u : Nat) (hu : u≤1) := target_window hn occ inside (u:=u) hu (by omega)
      have m := le 0 (by decide) 1 (by decide)
      have y := cy.bin 0 (j+1)
      have z := cy.top j (by omega)
      exact Nat.le_trans (Nat.add_le_add (compare_triple (le 0 (by decide)))
        (compare_triple (le 1 (by decide)))) z
  · intro i j hi occ
    by_cases inside : deep n (i+1) j
    · have le (u : Nat) (lo : i ≤ u) (up : u ≤ i+2) :=
        actual_window (p:=p) (v:=v) (h:=h) (f:=f) inside (u:=u) up (by omega)
      have m := le (i+1) (by omega) (by omega) 1 (by decide)
      have x : j%(2*n)+2 < n := by unfold deep at inside; omega
      have y := actual_bin ok v h (i+1) (j%(2*n)+1) (by omega) (by omega)
      have z := actual_body ok v h i (j%(2*n)) (by omega) x (by omega)
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (compare_triple (le i (by omega) (by omega)))
        (compare_triple (le (i+1) (by omega) (by omega))))
        (compare_triple (le (i+2) (by omega) (by omega)))) z
    · have le (u : Nat) (lo : i ≤ u) (up : u ≤ i+2) :=
        target_window hn occ inside (u:=u) up (by omega)
      have m := le (i+1) (by omega) (by omega) 1 (by decide)
      have y := cy.bin (i+1) (j+1)
      have z := cy.body i j hi (by omega)
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (compare_triple (le i (by omega) (by omega)))
        (compare_triple (le (i+1) (by omega) (by omega))))
        (compare_triple (le (i+2) (by omega) (by omega)))) z
  · intro j occ
    have out : ¬deep n (5*blocks n+3-1) j := by unfold deep; omega
    have le := target_window hn occ out (u:=5*blocks n+3-1) (by omega) (by omega)
    have ls := target_window hn occ out (u:=5*blocks n+3-2) (by omega) (by omega)
    have m := le 1 (by decide)
    have y := cy.bin (5*blocks n+3-1) (j+1)
    have z := cy.bottom j (by omega)
    exact Nat.le_trans (Nat.add_le_add (compare_triple ls) (compare_triple le)) z

end GuardStrips.Arms
