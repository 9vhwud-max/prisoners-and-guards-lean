import GuardStrips.RigidLocal

/-! Sliding windows of a binary grid. Indices are **row, column**, zero-based.
The first index advances downward; the second advances to the right. -/
namespace GuardStrips.Rigid

abbrev Grid := Nat → Nat → Nat
def Binary (f : Grid) : Prop := ∀ i j, f i j ≤ 1

def mask (f : Grid) (i j : Nat) : Nat :=
  f i j + 2*f i (j+1) + 4*f i (j+2) + 8*f i (j+3) + 16*f i (j+4)

def window (f : Grid) (i j : Nat) : Tile :=
  ⟨mask f i j, mask f (i+1) j, mask f (i+2) j, mask f (i+3) j⟩

def Meets (p q : Tile) : Prop :=
  p.a/2 = q.a%16 ∧ p.b/2 = q.b%16 ∧ p.c/2 = q.c%16 ∧ p.d/2 = q.d%16

instance (p q : Tile) : Decidable (Meets p q) := by unfold Meets; infer_instance

def HH (p : Tile) : Prop := p.a = p.b ∧ (p.a = 10 ∨ p.a = 21)

instance (p : Tile) : Decidable (HH p) := by unfold HH; infer_instance

def PX (f : Grid) (L : Nat) : Prop := ∀ i j, f i (j+L) = f i j
def PY (f : Grid) (d : Nat) : Prop := ∀ i j, f (i+d) j = f i j

def Law (f : Grid) : Prop := ∀ i j, Valid (window f i j)
def Tight (f : Grid) : Prop := ∀ i j, lhs (window f i j) = rhs (window f i j)
def Seam (f : Grid) : Prop := ∀ j, HH (window f 0 j)

variable {f : Grid} {L d : Nat}

theorem mask_info (bin : Binary f) (i j : Nat) :
    mask f i j < 32 ∧
    mask f i j / 2 = mask f i (j+1) % 16 ∧
    pc (mask f i j) = f i j + f i (j+1) + f i (j+2) + f i (j+3) + f i (j+4) := by
  have h0 := bin i j
  have h1 := bin i (j+1)
  have h2 := bin i (j+2)
  have h3 := bin i (j+3)
  have h4 := bin i (j+4)
  unfold pc mask
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

theorem window_meets (bin : Binary f) (i j : Nat) :
    Meets (window f i j) (window f i (j+1)) :=
  ⟨(mask_info bin _ _).2.1, (mask_info bin _ _).2.1,
   (mask_info bin _ _).2.1, (mask_info bin _ _).2.1⟩

theorem mask_px (px : PX f L) (i j : Nat) : mask f i (j+L) = mask f i j := by
  have r (k : Nat) : f i (j+L+k) = f i (j+k) := by
    rw [show j+L+k = j+k+L by omega, px]
  unfold mask
  rw [r, r, r, r, px]

theorem mask_py (py : PY f d) (i j : Nat) : mask f (i+d) j = mask f i j := by
  unfold mask
  unfold PY at py
  simp only [py]

theorem window_px (px : PX f L) (i j : Nat) : window f i (j+L) = window f i j := by
  simp only [window, mask_px px]

theorem window_py (py : PY f d) (i j : Nat) : window f (i+d) j = window f i j := by
  have r (k : Nat) : mask f (i+d+k) j = mask f (i+k) j := by
    rw [show i+d+k = i+k+d by omega, mask_py py]
  unfold window
  rw [r, r, r, mask_py py]

theorem right_eq (bin : Binary f) (i j : Nat) :
    right (window f i j) = left (window f i (j+1)) := by
  obtain ⟨ha,hb,hc,hd⟩ := window_meets bin i j
  rw [right, left, ha, hb, hc, hd]

theorem bottom_eq (f : Grid) (i j : Nat) :
    bottom (window f i j) = top (window f (i+1) j) := rfl

end GuardStrips.Rigid