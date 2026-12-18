import GuardStrips.PatchTransfer

/-! # Packed frontier and the four exterior centres

Column j is the j-th editable diagonal x-y=lo+j. Each packed row
has four frozen columns on each side; the editable mask starts at
bit 4. In three successive rows the centre with offset j reads
A[j..j+2], B[j-1..j+1], C[j-2..j]. Hence C[j] can replace A[j]
in the state as soon as this centre has been checked.
-/

namespace GuardStrips.PatchTransfer

def bit (a i : Nat) := (a.testBit i).toNat
def pack (frame mask : Nat) := frame ||| (mask <<< 4)
def outside (w row : Nat) := row ^^^ (((row >>> 4) % 2^w) <<< 4)
def Clear (w frame : Nat) : Prop := ∀ j, j < w → frame.testBit (j+4) = false

variable {w j a b c A C : Nat}

theorem outside_clear (w row : Nat) : Clear w (outside w row) := by
  intro j hj
  simp [outside,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,hj,Nat.add_comm 4 j]

theorem packed (h : Clear w A) (hj : j < w) : bit (pack A a) (j+4) = bit a j := by
  simp [bit,pack,Nat.testBit_or,h j hj,Nat.testBit_shiftLeft]

private theorem bit_high (ha : a < 2^w) (hj : w ≤ j) : a.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj))

def mix (j a c : Nat) := ((a >>> j) <<< j) ||| (c % 2^j)

theorem mix_reads (j a c i : Nat) :
    (mix j a c).testBit i = if i < j then c.testBit i else a.testBit i := by
  by_cases e : i < j
  · simp [mix,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,e,
      show ¬ i ≥ j by omega]
  · simp [mix,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow,e,show i ≥ j by omega,show j+(i-j)=i by omega]

theorem mix_zero (a c : Nat) : mix 0 a c = a :=
  Nat.eq_of_testBit_eq (fun i => by simp [mix_reads])

theorem mix_full (ha : a < 2^w) (hc : c < 2^w) : mix w a c = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mix_reads]
  split
  · rfl
  · rename_i e
    rw [bit_high ha (by omega),bit_high hc (by omega)]

theorem mix_bound (ha : a < 2^w) (hc : c < 2^w) (j : Nat) : mix j a c < 2^w := by
  have e : mix j a c % 2^w = mix j a c := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases q : i < w
    · simp [q]
    · simp [mix_reads,bit_high ha (j:=i) (by omega),bit_high hc (j:=i) (by omega)]
  exact e ▸ Nat.mod_lt _ (by omega : 0 < 2^w)

def mate (j z : Nat) := z ^^^ (2^j)

theorem mate_bound (hj : j < w) (ha : a < 2^w) : mate j a < 2^w :=
  Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) hj)

theorem other_bit (a j : Nat) : bit (mate j a) j + bit a j = 1 := by
  simp only [bit,mate,Nat.testBit_xor,Nat.testBit_two_pow,decide_true]
  cases a.testBit j <;> rfl

theorem pair_cases (j x z : Nat) :
    x = z ∨ x = mate j z ↔ ∀ i, i ≠ j → x.testBit i = z.testBit i := by
  constructor
  · rintro (rfl|rfl) i ne
    · rfl
    · simp [mate,Nat.testBit_xor,Ne.symm ne]
  · intro all
    by_cases e : x.testBit j = z.testBit j
    · exact .inl (Nat.eq_of_testBit_eq fun i => if eq : i=j then eq ▸ e else all i eq)
    · right
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases q : i=j
      · subst i
        simp only [mate,Nat.testBit_xor,Nat.testBit_two_pow,decide_true]
        cases u : x.testBit j <;> cases v : z.testBit j <;> simp_all
      · simp [mate,Nat.testBit_xor,Ne.symm q,all i q]

theorem pair_mix (j a c : Nat) :
    mix j a c = mix (j+1) a c ∨ mix j a c = mate j (mix (j+1) a c) := by
  apply (pair_cases ..).mpr
  intro i ne
  simp only [mix_reads]
  split <;> split <;> first | rfl | omega

/-- x is the physical diagonal offset relative to lo-2. -/
def window (u B v x : Nat) : Prop :=
  bit B (x+2) = 0 ∨
    bit u (x+2) + bit u (x+3) + bit u (x+4) +
    bit B (x+1) + bit B (x+3) + bit v x + bit v (x+1) + bit v (x+2) ≤ 4

def left (A B C a : Nat) :=
  window (pack A (a%4)) B C 0 ∧ window (pack A (a%4)) B C 1

def right (w A B C c : Nat) :=
  let v := pack C ((c >>> (w-2)) <<< (w-2))
  window A B v (w+2) ∧ window A B v (w+3)

/-- The left checks depend on the two lowest bits of A, not on C. -/
theorem left_exact (A B C a c : Nat) :
    left A B C a ↔ window (pack A a) B (pack C c) 0 ∧
      window (pack A a) B (pack C c) 1 := by
  have e (i : Nat) (hi : i ≤ 5) : bit (pack A (a%4)) i = bit (pack A a) i := by
    have t := Nat.testBit_mod_two_pow a 2 (i-4)
    rw [show 2^2 = 4 by decide,decide_eq_true (show i-4 < 2 by omega),Bool.true_and] at t
    simp only [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,t]
  have f (i : Nat) (hi : i ≤ 3) : bit (pack C c) i = bit C i := by
    simp [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬ i ≥ 4 by omega]
  simp only [left,window,e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide),
    f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide)]

/-- The right checks depend on the two highest editable bits of C,
not on A. -/
theorem right_exact (B C c : Nat) (ha : a < 2^w) :
    right w A B C c ↔ window (pack A a) B (pack C c) (w+2) ∧
      window (pack A a) B (pack C c) (w+3) := by
  have e (i : Nat) (hi : w+4 ≤ i) : bit (pack A a) i = bit A i := by
    simp [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,bit_high ha (j:=i-4) (by omega)]
  have f (i : Nat) (hi : w+2 ≤ i) :
      bit (pack C ((c >>> (w-2)) <<< (w-2))) i = bit (pack C c) i := by
    simp [bit,pack,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      show i-4 ≥ w-2 by omega, show w-2+(i-4-(w-2))=i-4 by omega]
  simp only [right,window,Nat.add_assoc,Nat.reduceAdd,
    e (w+4) (by omega),e (w+5) (by omega),e (w+6) (by omega),e (w+7) (by omega),
    f (w+2) (by omega),f (w+3) (by omega),f (w+4) (by omega),f (w+5) (by omega)]

end GuardStrips.PatchTransfer
