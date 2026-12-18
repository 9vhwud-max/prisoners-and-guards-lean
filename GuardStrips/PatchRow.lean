import GuardStrips.PatchButterfly

/-!
# Exact row maximization

For fixed packed middle row B and end frames A,C, eliminate the bits
of the first editable mask in order. The final score is the maximum
over all legal first masks, prior to the row gain, which depends only
on the newly chosen last mask. The transpose is a change of indices.
-/

namespace GuardStrips.PatchTransfer

variable {w j a c A B C z : Nat} {p : Nat → Int}

instance (A B C a : Nat) : Decidable (left A B C a) := by
  unfold left window
  infer_instance

instance (w A B C c : Nat) : Decidable (right w A B C c) := by
  simp only [right,window]
  infer_instance

def stage (A B C : Nat) (p : Nat → Int) : Nat → Nat → Int
  | 0, a => if left A B C a then p a else -128
  | j+1, z => update A B C j (stage A B C p j) z

def best (w A B C : Nat) (p : Nat → Int) (c : Nat) : Int :=
  if right w A B C c then stage A B C p w c else -128

def Allowed (w A B C a c : Nat) : Prop :=
  ∀ x, x < w+4 → window (pack A a) B (pack C c) x

private theorem stage_bound (hp : ∀ t, t < 2^w → p t ≤ 127)
    (hz : z < 2^w) (j : Nat) : stage A B C p j z ≤ 127 := by
  cases j with
  | zero =>
    rw [stage]
    have := hp z hz
    split <;> omega
  | succ j =>
    rw [stage,update]
    unfold mask
    split <;> split <;> omega

private theorem bound (fa : Clear w A) (fc : Clear w C)
    (hp : ∀ t, t < 2^w → p t ≤ 127) (ha : a < 2^w) (hc : c < 2^w)
    (h : Allowed w A B C a c) (hj : j ≤ w) :
    p a ≤ stage A B C p j (mix j a c) := by
  induction j with
  | zero =>
    have l : left A B C a := (left_exact A B C a c).mpr ⟨h 0 (by omega),h 1 (by omega)⟩
    rw [mix_zero,stage,ite_eq_left l]
    exact Int.le_refl _
  | succ j ih =>
    rw [stage]
    apply Int.le_trans (ih (by omega))
    exact update_upper (stage_bound hp (mix_bound ha hc j) j)
      (pair_mix j a c) ((gate_exact fa fc (by omega : j < w) B a c).mpr (h _ (by omega)))

private theorem attain (fa : Clear w A) (fc : Clear w C)
    (hp : ∀ t, t < 2^w → p t ≤ 127) (hj : j ≤ w)
    (hz : z < 2^w) (low : ∀ i, i < j → z.testBit i = c.testBit i)
    (pos : -128 < stage A B C p j z) :
    ∃ a, a < 2^w ∧ mix j a c = z ∧ p a = stage A B C p j z ∧
      left A B C a ∧ ∀ i, i < j → window (pack A a) B (pack C c) (i+2) := by
  induction j generalizing z with
  | zero =>
    rw [stage] at pos ⊢
    split at pos
    · rename_i l
      exact ⟨z,hz,mix_zero z c,(ite_eq_left l).symm,l,fun _ e => by omega⟩
    · omega
  | succ j ih =>
    rw [stage] at pos ⊢
    have jw : j < w := by omega
    obtain ⟨x,hx,pair,pass,score⟩ :=
      update_attains (p:=stage A B C p j) (fun u hu => stage_bound hp hu j) jw hz pos
    have off := (pair_cases ..).mp pair
    have xl (i : Nat) (hi : i < j) : x.testBit i = c.testBit i :=
      (off i (by omega)).trans (low i (by omega))
    obtain ⟨a,ha,xe,eq,l,prior⟩ := ih (by omega) hx xl (by omega)
    have ze : mix (j+1) a c = z := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [mix_reads]
      split
      · rename_i e
        exact (low i e).symm
      · have d := off i (by omega)
        rw [← xe,mix_reads,ite_eq_right (by omega)] at d
        exact d
    refine ⟨a,ha,ze,eq.trans score,l,?_⟩
    intro i hi
    by_cases e : i=j
    · rw [e,← gate_exact fa fc jw,xe,ze]
      exact pass
    · exact prior i (by omega)

/-- The two exterior filters and the w two-way maxima implement exactly
the three-row relaxation at each output column mask. A non-sentinel
result always has an admissible witness, not just an upper bound. -/
theorem row_exact (fa : Clear w A) (fc : Clear w C) (B : Nat)
    (hp : ∀ t, t < 2^w → p t ≤ 127) (hc : c < 2^w) :
    (∀ a, a < 2^w → Allowed w A B C a c → p a ≤ best w A B C p c) ∧
    (-128 < best w A B C p c →
      ∃ a, a < 2^w ∧ Allowed w A B C a c ∧ p a = best w A B C p c) := by
  constructor
  · intro a ha h
    have r : right w A B C c := (right_exact B C c ha).mpr ⟨h _ (by omega),h _ (by omega)⟩
    have d := bound fa fc hp ha hc h (Nat.le_refl w)
    rw [best,ite_eq_left r]
    rwa [mix_full ha hc] at d
  · intro pos
    unfold best at pos ⊢
    split at pos
    · rename_i r
      rw [ite_eq_left r]
      obtain ⟨a,ha,_,score,l,active⟩ := attain fa fc hp (Nat.le_refl w) hc
        (c:=c) (fun _ _ => rfl) pos
      obtain ⟨l0,l1⟩ := (left_exact A B C a c).mp l
      obtain ⟨r0,r1⟩ := (right_exact B C c ha).mp r
      refine ⟨a,ha,?_,score⟩
      intro x hx
      rcases (show x=0 ∨ x=1 ∨ (2 ≤ x ∧ x < w+2) ∨ x=w+2 ∨ x=w+3 by omega) with
        rfl|rfl|mid|rfl|rfl
      · exact l0
      · exact l1
      · simpa only [Nat.sub_add_cancel mid.1] using active (x-2) (by omega)
      · exact r0
      · exact r1
    · omega

end GuardStrips.PatchTransfer
