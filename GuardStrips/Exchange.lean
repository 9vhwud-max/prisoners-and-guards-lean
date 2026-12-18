import GuardStrips.Signed

/-! Graft-template disagreement graph. Select any template-only sites,
and remove graft-only sites covering their radius-two neighbourhood.
Each affected cylinder window is then dominated by a legal parent. -/
namespace GuardStrips.Arms.Exchange
open Rings Band Rigid
abbrev Mask := Bool → Bool → Nat → Nat → Bool

def gain (n : Nat) (f : Field) (p : Plan) (U : Mask) : Values := fun v h t x =>
  if U v h t x then target p v h t x - graft n f p v h t x else 0

def loss (n : Nat) (f : Field) (p : Plan) (V : Mask) : Values := fun v h t x =>
  if V v h t x then graft n f p v h t x - target p v h t x else 0

/-- Coordinates here are ordinary (not wrapped) coordinates inside the
trapezoid. The horizontal padding separates different translates. -/
def Covers (n : Nat) (f : Field) (p : Plan) (U V : Mask) : Prop :=
  ∀ v h t x u y, zone n t x → zone n u y →
    t ≤ u+2 → u ≤ t+2 → x ≤ y+2 → y ≤ x+2 →
    0 < gain n f p U v h t x →
    target p v h u y < graft n f p v h u y → V v h u y = true

def change (n : Nat) (g : Values) (v h : Bool) : Rigid.Grid := fun t j =>
  if zone n t (j%(2*n)) then g v h t (j%(2*n)) else 0

def splice (n : Nat) (f : Field) (p : Plan) (U V : Mask) (v h : Bool) : Rigid.Grid := fun t j =>
  hybrid n f p v h t j + change n (gain n f p U) v h t j -
    change n (loss n f p V) v h t j

private theorem local_le {a b : Rigid.Grid} {i j : Nat}
    (le : ∀ r c, r ≤ 2 → c ≤ 2 → a (i+r) (j+c) ≤ b (i+r) (j+c))
    (r : Nat) (hr : r ≤ 2) : triple a (i+r) j ≤ triple b (i+r) j :=
  Nat.add_le_add (Nat.add_le_add (le r 0 hr (by decide)) (le r 1 hr (by decide)))
    (le r 2 hr (by decide))

private theorem inherit_law {a b g : Rigid.Grid} {d w : Nat} (hd : 3 ≤ d)
    (A : Cylinder a d w) (B : Cylinder b d w) (bin : Binary g) (px : PX g w)
    (dom : ∀ i j, (∀ r c, r ≤ 2 → c ≤ 2 → g (i+r) (j+c) ≤ a (i+r) (j+c)) ∨
                  (∀ r c, r ≤ 2 → c ≤ 2 → g (i+r) (j+c) ≤ b (i+r) (j+c))) :
    Cylinder g d w := by
  refine ⟨bin,px,?_,?_,?_⟩
  · intro j occ
    have side {q : Rigid.Grid} (Q : Cylinder q d w)
        (h : ∀ r c, r ≤ 2 → c ≤ 2 → g (0+r) (j+c) ≤ q (0+r) (j+c)) :
        triple g 0 j + triple g 1 j ≤ 3 := by
      have e := h 0 1 (by decide) (by decide)
      simp only [Nat.add_zero] at e
      have := Q.bin 0 (j+1)
      exact Nat.le_trans (Nat.add_le_add (local_le h 0 (by decide)) (local_le h 1 (by decide)))
        (Q.top j (by omega))
    exact (dom 0 j).elim (side A) (side B)
  · intro i j room occ
    have side {q : Rigid.Grid} (Q : Cylinder q d w)
        (h : ∀ r c, r ≤ 2 → c ≤ 2 → g (i+r) (j+c) ≤ q (i+r) (j+c)) :
        triple g i j + triple g (i+1) j + triple g (i+2) j ≤ 5 := by
      have := h 1 1 (by decide) (by decide)
      have := Q.bin (i+1) (j+1)
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (local_le h 0 (by decide))
        (local_le h 1 (by decide))) (local_le h 2 (by decide))) (Q.body i j room (by omega))
    exact (dom i j).elim (side A) (side B)
  · intro j occ
    have side {q : Rigid.Grid} (Q : Cylinder q d w)
        (h : ∀ r c, r ≤ 2 → c ≤ 2 → g (d-2+r) (j+c) ≤ q (d-2+r) (j+c)) :
        triple g (d-2) j + triple g (d-1) j ≤ 3 := by
      have u := h 1 1 (by decide) (by decide)
      have := Q.bin (d-1) (j+1)
      have e : d-2+1=d-1 := by omega
      rw [e] at u
      have v := local_le h 1 (by decide)
      rw [e] at v
      exact Nat.le_trans (Nat.add_le_add (local_le h 0 (by decide)) v) (Q.bottom j (by omega))
    exact (dom (d-2) j).elim (side A) (side B)

variable {n : Nat} {f : Field} {p : Plan} {U V : Mask} {v h : Bool}

private theorem stripe (n : Nat) (p : Plan) (v h : Bool) (t j : Nat) :
    target p v h t (j%(2*n)) = target p v h t j := by
  have eq (k : Nat) : (j%(2*n)+k)%2 = (j+k)%2 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd j (Nat.dvd_mul_right 2 n), ← Nat.add_mod]
  simp only [target,Diagonal.stripe,Nat.add_left_comm 1,eq]

private theorem wrap {t j c : Nat} (hn : 20 ≤ n) (hc : c ≤ 2) (z : zone n t ((j+c)%(2*n))) :
    (j+c)%(2*n) = j%(2*n)+c := by
  unfold zone at z
  have := Nat.mod_lt j (show 0 < 2*n by omega)
  rw [← Nat.mod_add_mod] at z ⊢
  by_cases lt : j%(2*n)+c < 2*n
  · exact Nat.mod_eq_of_lt lt
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at z
  omega

private theorem added {i j : Nat}
    (e : hybrid n f p v h i j < splice n f p U V v h i j) :
    zone n i (j%(2*n)) ∧ 0 < gain n f p U v h i (j%(2*n)) := by
  unfold splice change at e
  split at e
  · exact ⟨by assumption,by omega⟩
  · omega

private theorem above {i j : Nat}
    (e : target p v h i j < splice n f p U V v h i j) :
    zone n i (j%(2*n)) ∧ target p v h i (j%(2*n)) < graft n f p v h i (j%(2*n)) ∧
      V v h i (j%(2*n)) ≠ true := by
  rw [← stripe n p v h i j] at e
  unfold splice change hybrid at e
  split at e
  · rename_i z
    refine ⟨z,?_⟩
    unfold gain loss at e
    split at e <;> split at e <;> constructor <;> first | assumption | omega
  · rename_i z
    rw [graft,ite_eq_right z] at e
    omega

theorem splice_cylinder (hn : 20 ≤ n) (ok : legal n f) (safe : Covers n f p U V)
    (v h : Bool) : Cylinder (splice n f p U V v h) (5*blocks n+3) (2*n) := by
  have A := hybrid_cylinder n hn f ok p v h
  have B := target_cylinder p v h (blocks n) n
  apply inherit_law (by omega) A B
  · intro i j
    have a := A.bin i j
    have b := B.bin i j
    rw [← stripe n p v h i j] at b
    unfold hybrid at a
    unfold splice change hybrid gain
    split <;> first | omega | split <;> omega
  · intro i j
    simp [splice,change,hybrid]
  · intro i j
    apply Classical.or_iff_not_imp_left.mpr
    intro no r c hr hc
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨z,g,absent⟩ := above bad
    apply no
    intro a b ha hb
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨w,k⟩ := added e
    have := wrap hn hb w
    have := wrap hn hc z
    exact absent (safe v h _ _ _ _ w z (by omega) (by omega) (by omega) (by omega) k g)

end GuardStrips.Arms.Exchange
