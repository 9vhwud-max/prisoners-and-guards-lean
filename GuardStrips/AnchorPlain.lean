import GuardStrips.ExtensionStrict

/-! # Transposing a legal periodic grid

The bit at position one in the second row of every valid window
already sees a complete 3 by 3 neighbourhood. -/
namespace GuardStrips.Anchor
open Rigid
set_option maxHeartbeats 1100000
variable {L : Nat} {g : Rigid.Grid}

theorem binary_transpose (b : Binary g) : Binary (fun i j => g j i) :=
  fun i j => b j i

theorem px_transpose (py : PY g L) : PX (fun i j => g j i) L :=
  fun i j => py j i

theorem py_transpose (px : PX g L) : PY (fun i j => g j i) L :=
  fun i j => px j i

theorem total_transpose (L : Nat) (g : Rigid.Grid) : total L L (fun i j => g j i) = total L L g :=
  (Extension.turn_total L g).symm

private theorem triple : ∀ a b c d e : Fin 2,
    let m := a.val + 2*b.val + 4*c.val + 8*d.val + 16*e.val
    bit m 1 = b.val ∧ pc (m &&& 7) = a.val+b.val+c.val := by decide +kernel

private theorem first_three (b : Binary g) (i j : Nat) :
    bit (mask g i j) 1 = g i (j+1) ∧
      pc (mask g i j &&& 7) = g i j + g i (j+1) + g i (j+2) :=
  triple ⟨_,Nat.lt_succ_of_le (b i j)⟩ ⟨_,Nat.lt_succ_of_le (b i (j+1))⟩
    ⟨_,Nat.lt_succ_of_le (b i (j+2))⟩ ⟨_,Nat.lt_succ_of_le (b i (j+3))⟩
    ⟨_,Nat.lt_succ_of_le (b i (j+4))⟩

theorem plain (b : Binary g) (h : Law g) : Plain g := by
  intro i j
  obtain ⟨u,v,w,_,ok⟩ := h i j
  simp only [checked,Bool.and_eq_true] at ok
  have t := ok.1.1.2
  rw [row_meaning u v w,rowTest,List.all_eq_true] at t
  have s := t 1 (List.mem_range.mpr (by decide))
  change (bit (mask g (i+1) j) 1 == 0 || decide
    (pc (mask g i j &&& 7) + pc (mask g (i+1) j &&& 7) +
      pc (mask g (i+2) j &&& 7) ≤ 5)) = true at s
  rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,(first_three b (i+1) j).1,
    (first_three b i j).2,(first_three b (i+1) j).2,(first_three b (i+2) j).2] at s
  omega

theorem plain_transpose (h : Plain g) : Plain (fun i j => g j i) := by
  intro i j
  have t := h j i
  dsimp only
  omega

theorem law_transpose (b : Binary g) (h : Law g) (pos : 0 < L)
    (px : PX g L) (py : PY g L) : Law (fun i j => g j i) :=
  law_of_plain (binary_transpose b) (plain_transpose (plain b h)) pos pos
    (px_transpose py) (py_transpose px)

end GuardStrips.Anchor
