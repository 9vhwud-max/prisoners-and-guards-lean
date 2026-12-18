import GuardStrips.CostTurn

/-! # Exact total of the sixteen-term square cost

Turn the periodic grid, rather than rechecking a new inequality on
five-by-five windows. The same one-period mass identity then applies
to each orientation, with every translate counted separately. -/
namespace GuardStrips.Pressure
open Rigid
set_option maxHeartbeats 1600000
variable {n : Nat} {g : Rigid.Grid}

namespace Turn

theorem window_Y (hn : 0<n) (py : PY g n) (i j : Nat) :
    window (flipY n g) i j = rows (window g (back n (i+3)) j) := by
  have s (u k : Nat) : mask g (back n (u+k)+k) j = mask g (back n u) j :=
    shift hn (fun x => mask g x j) (fun x => mask_py py x j) u k
  have eq (u : Nat) : mask (flipY n g) u j = mask g (back n u) j := rfl
  simp only [window,rows,eq]
  rw [s i 3,s (i+1) 2,s (i+2) 1]

private theorem reversed (a b c d e : Nat)
    (a1 : a≤1) (b1 : b≤1) (c1 : c≤1) (d1 : d≤1) (e1 : e≤1) :
    e + 2*d + 4*c + 8*b + 16*a = rev5 (a + 2*b + 4*c + 8*d + 16*e) := by
  unfold rev5
  omega

theorem window_X (hn : 0<n) (bin : Binary g) (px : PX g n) (i j : Nat) :
    window (flipX n g) i j = cols (window g i (back n (j+4))) := by
  have v (a : Nat) : mask (flipX n g) a j = rev5 (mask g a (back n (j+4))) := by
    have s (u k : Nat) := shift hn (g a) (px a) u k
    unfold mask flipX
    rw [s j 4,s (j+1) 3,s (j+2) 2,s (j+3) 1]
    exact reversed _ _ _ _ _ (bin _ _) (bin _ _) (bin _ _) (bin _ _) (bin _ _)
  simp only [window,cols,v]

def fee (n : Nat) (g : Rigid.Grid) (F : Tile → Nat) :=
  total n n (fun i j => F (window g i j))

theorem fee_Y (hn : 0<n) (py : PY g n) (F : Tile → Nat) :
    fee n (flipY n g) F = fee n g (fun t => F (rows t)) := by
  simp only [fee,total,window_Y hn py]
  exact sum_flip n (fun i => sum n fun j => F (rows (window g i j))) 3

theorem fee_X (hn : 0<n) (bin : Binary g) (px : PX g n) (F : Tile → Nat) :
    fee n (flipX n g) F = fee n g (fun t => F (cols t)) := by
  simp only [fee,total,window_X hn bin px]
  apply sum_congr
  intro i _
  exact sum_flip n (fun j => F (cols (window g i j))) 4

theorem basic (bin : Binary g) (ok : Plain g) (hn : 0<n) (px : PX g n) (py : PY g n) :
    fee n g slack + 1040 * total n n g = 624 * (n*n) :=
  balance bin (law_of_plain bin ok hn hn px py) px py

theorem both (bin : Binary g) (ok : Plain g) (hn : 0<n) (px : PX g n) (py : PY g n) :
    fee n g slack + fee n g (fun t => slack (rows t)) + 2080 * total n n g =
      1248 * (n*n) := by
  have a := basic bin ok hn px py
  have b := basic (g:=flipY n g) (fun _ _ => bin _ _) (flip_plain hn ok py) hn
    (flipY_px n px) (flipY_py n g)
  rw [fee_Y hn py,total_flipY] at b
  omega

theorem four (bin : Binary g) (ok : Plain g) (hn : 0<n) (px : PX g n) (py : PY g n) :
    fee n g sym + 4160 * total n n g = 2496 * (n*n) := by
  have a := both bin ok hn px py
  have b := both (g:=flipX n g) (fun _ _ => bin _ _) (flipX_plain hn ok px) hn
    (flipX_px n g) (flipX_py n py)
  rw [fee_X hn bin px,fee_X hn bin px,total_flipX] at b
  have split : fee n g sym = fee n g slack + fee n g (fun t => slack (rows t))
      + fee n g (fun t => slack (cols t)) + fee n g (fun t => slack (rows (cols t))) := by
    simp only [fee,total,sym,sum_add]
  rw [split]
  omega

theorem eight (bin : Binary g) (ok : Plain g) (hn : 0<n) (px : PX g n) (py : PY g n) :
    total n n (halfCost g) + 8320 * total n n g = 4992 * (n*n) := by
  have a := four bin ok hn px py
  have u : total n n (halfCost g) = fee n g sym + fee n g sym := by
    have v := sum_rot (n:=n) (fun i => sum n fun j => sym (window g i j))
      (by intro i;simp only [window_py py]) 1
    unfold halfCost
    simp only [fee,total,sum_add,v]
  rw [u]
  omega

end Turn

/-- Exact mass balance; n need not be a least period. -/
theorem cost_balance (bin : Binary g) (ok : Plain g) (hn : 0<n) (px : PX g n) (py : PY g n) :
    total n n (cost g) + 16640 * total n n g = 9984 * (n*n) := by
  have a := Turn.eight bin ok hn px py
  have b := Turn.eight (g:=trans g) (fun i j => bin j i) (Turn.trans_plain ok) hn
    (fun i j => py j i) (fun i j => px j i)
  rw [Turn.total_trans] at b
  have u : total n n (cost g) = total n n (halfCost g) + total n n (trans (halfCost (trans g))) := by
    unfold cost
    simp only [total,sum_add]
    rfl
  rw [u,Turn.total_trans]
  omega

end GuardStrips.Pressure
