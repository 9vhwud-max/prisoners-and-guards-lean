import GuardStrips.AnchorPlain
import GuardStrips.AnchorEdge

/-! # Two perpendicular alternating seams

The optional pair of crossing bonuses changes neither open seam. Both
coordinates are one-based on the old board; the two seam coordinates
are n+1 and n+2 (the latter is congruent to 0). -/
namespace GuardStrips.Anchor
open Rings Extension
set_option maxHeartbeats 1600000

structure HH (n : Nat) (g : Rigid.Grid) : Prop where
  cells : ∀ i, 1 ≤ i → i ≤ n → g i (n+1) = i%2 ∧ g i (n+2) = i%2
  old : ∃ f : Field, legal n f ∧ ∀ x y, x<n → y<n → g (y+1) (n+3+x) = f x y

variable {n : Nat} {f : Field} {g : Rigid.Grid}

private theorem both (hf : legal n f) (px : Rigid.PX g (n+2))
    (py : Rigid.PY g (n+2))
    (agree : ∀ i < n, ∀ j, g (i+1) j = extend n f (i+1) j ∧
      g j (i+1) = extend n f j (i+1)) :
    HH n g ∧ HH n (fun i j => g j i) := by
  have col (i : Nat) (hi : 1 ≤ i) (he : i ≤ n) (j : Nat)
      (a : j = 0 ∨ j = n+1) : g i j = i%2 ∧ g j i = i%2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have m := (middle_old (n:=n) (x:=i) (by omega)).2.1
    have t := agree i (by omega) j
    rw [t.1,t.2,gap_col hf a,gap_row hf a,m]
    exact ⟨rfl,rfl⟩
  refine ⟨⟨?_,f,hf,?_⟩,⟨?_,turn f,turn_legal hf,?_⟩⟩
  · intro i a b
    exact ⟨(col i a b _ (.inr rfl)).1,
      (show g i (n+2) = g i 0 from by simpa only [Nat.zero_add] using px i 0).trans
        (col i a b _ (.inl rfl)).1⟩
  · intro x y hx hy
    rw [show n+3+x=x+1+(n+2) by omega,px,(agree y hy _).1,original_cell f hx hy]
  · intro i a b
    exact ⟨(col i a b _ (.inr rfl)).2,
      (show g (n+2) i = g 0 i from by simpa only [Nat.zero_add] using py 0 i).trans
        (col i a b _ (.inl rfl)).2⟩
  · intro x y hx hy
    rw [show n+3+x=x+1+(n+2) by omega,py,(agree y hy _).2,original_cell f hy hx]
    rfl

theorem square (hn : 2 ≤ n) (hf : legal n f) :
    ∃ g : Rigid.Grid, Rigid.Binary g ∧ Rigid.Law g ∧ Rigid.PX g (n+2) ∧
      Rigid.PY g (n+2) ∧ Rigid.total (n+2) (n+2) g = total n f + 2*n + 2 ∧
      HH n g ∧ HH n (fun i j => g j i) := by
  by_cases he : n%2 = 0
  · obtain ⟨a,ha,eq,choice⟩ := oriented hn hf
    refine ⟨joined n a false,joined_binary ha false,joined_law hn he ha choice,
      joined_px n a false,joined_py n a false,?_,?_⟩
    · rw [joined_count ha,eq]; omega
    · apply both ha (joined_px n a false) (joined_py n a false)
      intro i hi j
      simp [joined,cap_old hi]
  · refine ⟨extend n f,binary hf,law hn hf,px n f,py n f,?_,
      both hf (px n f) (py n f) (fun _ _ _ => ⟨rfl,rfl⟩)⟩
    rw [extend_count hf]; omega

theorem masks (s : HH n g) {i : Nat} (hi : 1 ≤ i) (he : i+4 ≤ n) :
    Rigid.HH (Rigid.window (fun a b => g b a) (n+1) i) := by
  have a := s.cells i hi (by omega)
  have b := s.cells (i+1) (by omega) (by omega)
  have c := s.cells (i+2) (by omega) (by omega)
  have d := s.cells (i+3) (by omega) (by omega)
  have e := s.cells (i+4) (by omega) he
  simp only [Rigid.HH,Rigid.window,Rigid.mask,show n+1+1=n+2 by rfl,
    a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]
  clear a b c d e
  by_cases h : i%2 = 0
  · exact ⟨trivial,.inl (by omega)⟩
  · exact ⟨trivial,.inr (by omega)⟩

end GuardStrips.Anchor
