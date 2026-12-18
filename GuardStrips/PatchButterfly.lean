import GuardStrips.PatchCell

/-! # Correctness of one in-place two-way maximum

For target bit c both predecessor scores are considered before either
score is overwritten. A retained bit costs 2*c, a flipped one costs 1.
The byte upper and lower cutoffs matter only for encoding the mask.
-/
namespace GuardStrips.PatchTransfer

variable {w j a c A B C x z : Nat}

/-- The two horizontal neighbours and four noncentral diagonal bits.
This expression is unchanged if bit j of z is flipped. -/
def others (A B C j z : Nat) :=
  bit B (j+3) + bit B (j+5) + bit (pack A z) (j+5) + bit (pack A z) (j+6) +
    bit (pack C z) (j+2) + bit (pack C z) (j+3)

def gate (A B C j z cost : Nat) : Prop :=
  bit B (j+4) = 0 ∨ others A B C j z + cost ≤ 4

instance (A B C j z cost : Nat) : Decidable (gate A B C j z cost) := by
  unfold gate
  infer_instance

private theorem high_pack (A j a c i : Nat) (h : j+5 ≤ i) :
    bit (pack A (mix (j+1) a c)) i = bit (pack A a) i := by
  simp only [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,mix_reads,
    ite_eq_right (show ¬ i-4 < j+1 by omega)]

private theorem low_pack (C j a c i : Nat) (h : i ≤ j+3) :
    bit (pack C (mix (j+1) a c)) i = bit (pack C c) i := by
  simp only [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,mix_reads,
    ite_eq_left (show i-4 < j+1 by omega)]

theorem gate_exact (ha : Clear w A) (hc : Clear w C) (hj : j < w) (B a c : Nat) :
    gate A B C j (mix (j+1) a c)
        (bit (mix j a c) j + bit (mix (j+1) a c) j) ↔
      window (pack A a) B (pack C c) (j+2) := by
  have e : bit (mix j a c) j = bit a j := by simp [bit,mix_reads]
  have d : bit (mix (j+1) a c) j = bit c j := by simp [bit,mix_reads]
  simp only [gate,others,window,e,d,Nat.add_assoc,Nat.reduceAdd,
    high_pack A j a c (j+5) (by omega),high_pack A j a c (j+6) (by omega),
    low_pack C j a c (j+2) (by omega),low_pack C j a c (j+3) (by omega),
    packed (a:=a) ha hj,packed (a:=c) hc hj]
  omega

def mask (p : Prop) [Decidable p] : Int := if p then 127 else -128

def update (A B C j : Nat) (p : Nat → Int) (z : Nat) : Int :=
  max (min (p z) (mask (gate A B C j z (2*bit z j))))
      (min (p (mate j z)) (mask (gate A B C j z 1)))

/-- Valid moves from legal byte scores are never discarded. -/
theorem update_upper {p : Nat → Int} (h : p x ≤ 127)
    (pair : x=z ∨ x=mate j z)
    (pass : gate A B C j z (bit x j + bit z j)) :
    p x ≤ update A B C j p z := by
  unfold update
  rcases pair with rfl|rfl
  · rw [← Nat.two_mul] at pass
    rw [mask,ite_eq_left pass]
    omega
  · rw [other_bit] at pass
    unfold mask
    rw [ite_eq_left pass]
    omega

/-- Every non-sentinel maximum is realized by a legal predecessor.
The frame bits are not counted again at the replaced position. -/
theorem update_attains {p : Nat → Int} (h : ∀ x, x < 2^w → p x ≤ 127)
    (hj : j < w) (hz : z < 2^w) (pos : -128 < update A B C j p z) :
    ∃ x, x < 2^w ∧ (x=z ∨ x=mate j z) ∧
      gate A B C j z (bit x j + bit z j) ∧ p x = update A B C j p z := by
  have m := mate_bound hj hz
  have := h z hz
  have := h _ m
  unfold update mask at *
  by_cases s : gate A B C j z (2*bit z j)
  · by_cases t : gate A B C j z 1
    · by_cases le : p (mate j z) ≤ p z
      · exact ⟨z,hz,.inl rfl,by rw [← Nat.two_mul]; exact s,by rw [ite_eq_left s,ite_eq_left t];omega⟩
      · exact ⟨_,m,.inr rfl,by rw [other_bit];exact t,by rw [ite_eq_left s,ite_eq_left t];omega⟩
    · rw [ite_eq_left s,ite_eq_right t] at pos ⊢
      exact ⟨z,hz,.inl rfl,by rw [← Nat.two_mul];exact s,by omega⟩
  · by_cases t : gate A B C j z 1
    · rw [ite_eq_right s,ite_eq_left t] at pos ⊢
      exact ⟨_,m,.inr rfl,by rw [other_bit];exact t,by omega⟩
    · rw [ite_eq_right s,ite_eq_right t] at pos
      omega

end GuardStrips.PatchTransfer
