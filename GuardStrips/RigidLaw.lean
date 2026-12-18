import GuardStrips.RigidWindow

/-! A local degree-four rule on the whole periodic grid implies the clipped
window hypothesis used by the density and rigidity certificates. -/
namespace GuardStrips.Rigid

/-- Indices are row, column. Only centres with two positive indices are
needed, since the completed grid is periodic in both directions. -/
def Plain (f : Grid) : Prop := ∀ i j, f (i+1) (j+1) = 0 ∨
    f i j + f i (j+1) + f i (j+2) + f (i+1) j + f (i+1) (j+2) +
    f (i+2) j + f (i+2) (j+1) + f (i+2) (j+2) ≤ 4

private def span3 (f : Grid) (i j : Nat) := f i j + f i (j+1) + f i (j+2)
private def part (a k : Nat) := pc (a &&& ((7 <<< k) >>> 1))

-- Look at seven consecutive cells, clipping to the five middle ones.
private def checkLine (a b c d e u v : Nat) : Bool :=
  let l := [a,b,c,d,e,u,v]
  let m := b + 2*c + 4*d + 8*e + 16*u
  (List.range 5).all fun k =>
    decide (bit m k = l[k+1]?.getD 0) &&
    decide (part m k ≤ l[k]?.getD 0 + l[k+1]?.getD 0 + l[k+2]?.getD 0)

private theorem clipped : ((List.range 2).all fun a =>
    (List.range 2).all fun b => (List.range 2).all fun c =>
    (List.range 2).all fun d => (List.range 2).all fun e =>
    (List.range 2).all fun u => (List.range 2).all fun v =>
      checkLine a b c d e u v) = true := by decide +kernel

variable {f : Grid}

private theorem clip (bin : Binary f) (i j k : Nat) (hk : k < 5) :
    bit (mask f i (j+1)) k = f i (j+k+1) ∧
    part (mask f i (j+1)) k ≤ span3 f i (j+k) := by
  have ok := clipped
  simp only [checkLine, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  have q (x : Nat) : f i x < 2 := Nat.lt_succ_of_le (bin i x)
  have e := ok _ (q j) _ (q (j+1)) _ (q (j+2)) _ (q (j+3))
    _ (q (j+4)) _ (q (j+5)) _ (q (j+6)) _ hk
  have hu : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> exact e

private theorem clipRow (bin : Binary f) (ok : Plain f) (i j a c : Nat)
    (ha : a = mask f i (j+1) ∨ a = 0) (hc : c = mask f (i+2) (j+1) ∨ c = 0) :
    rowOK a (mask f (i+1) (j+1)) c = true := by
  have lim (x y : Nat) (h : x = mask f y (j+1) ∨ x = 0) : x < 32 := by
    rcases h with rfl|rfl
    · exact (mask_info bin _ _).1
    · decide
  rw [row_meaning (lim _ _ ha) (mask_info bin _ _).1 (lim _ _ hc), rowTest,
      List.all_eq_true]
  intro k h
  have hk := List.mem_range.mp h
  have p (x y : Nat) (q : x = mask f y (j+1) ∨ x = 0) :
      part x k ≤ span3 f y (j+k) := by
    rcases q with rfl | rfl
    · exact (clip bin _ _ _ hk).2
    simp [part,pc]
  have e := clip bin (i+1) j k hk
  apply Bool.or_eq_true_iff.mpr
  rcases ok i (j+k) with empty | full
  · exact Or.inl (beq_iff_eq.mpr (e.1.trans empty))
  right
  apply decide_eq_true
  change part a k + part (mask f (i+1) (j+1)) k + part c k ≤ 5
  have pa := p _ _ ha
  have pc' := p _ _ hc
  have mid := bin (i+1) (j+k+1)
  unfold span3 at pa e pc'
  omega

private theorem law_succ (bin : Binary f) (ok : Plain f) (i j : Nat) :
    Valid (window f (i+1) (j+1)) := by
  refine ⟨(mask_info bin _ _).1, (mask_info bin _ _).1,
    (mask_info bin _ _).1, (mask_info bin _ _).1, ?_⟩
  simp only [checked, Bool.and_eq_true]
  exact ⟨⟨⟨clipRow bin ok i j _ _ (Or.inr rfl) (Or.inl rfl),
      clipRow bin ok (i+1) j _ _ (Or.inl rfl) (Or.inl rfl)⟩,
      clipRow bin ok (i+2) j _ _ (Or.inl rfl) (Or.inl rfl)⟩,
      clipRow bin ok (i+3) j _ _ (Or.inl rfl) (Or.inr rfl)⟩

theorem law_of_plain {d L : Nat} (bin : Binary f) (ok : Plain f)
    (posL : 0 < L) (posD : 0 < d) (px : PX f L) (py : PY f d) : Law f := by
  intro i j
  rw [← window_px px i j, ← window_py py i (j+L),
      show i+d = i+d-1+1 by omega, show j+L = j+L-1+1 by omega]
  exact law_succ bin ok _ _

end GuardStrips.Rigid