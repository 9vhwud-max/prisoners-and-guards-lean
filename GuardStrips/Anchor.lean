import GuardStrips.AnchorSeam

/-! # The stronger original-edge test at either alternating seam

The extension has the uniform degree-four rule, but the two original
lines next to each seam still satisfy the old boundary rule. In a
five-site fragment the neighbouring line is clipped at both ends. -/
namespace GuardStrips.Anchor
open Rings
set_option maxHeartbeats 2000000

private def digits (v : Nat → Nat) := v 0 + 2*v 1 + 4*v 2 + 8*v 3 + 16*v 4
private def clip (v : Nat → Nat) (k : Nat) :=
  (if k=0 then 0 else v (k-1)) + v k + (if k=4 then 0 else v (k+1))

private theorem decode : ∀ a b c d e : Fin 2, ∀ k : Fin 5,
    let v := fun i : Nat => [a.val,b.val,c.val,d.val,e.val][i]?.getD 0
    Rigid.bit (digits v) k.val = v k.val ∧
    Rigid.pc (digits v &&& ((7 <<< k.val) >>> 1)) = clip v k.val := by decide +kernel

private theorem read (v : Nat → Nat) (bin : ∀ j ≤ 4, v j < 2) (k : Fin 5) :
    Rigid.bit (digits v) k.val = v k.val ∧
    Rigid.pc (digits v &&& ((7 <<< k.val) >>> 1)) = clip v k.val := by
  have t := decode ⟨_,bin 0 (by decide)⟩ ⟨_,bin 1 (by decide)⟩
    ⟨_,bin 2 (by decide)⟩ ⟨_,bin 3 (by decide)⟩ ⟨_,bin 4 (by decide)⟩ k
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> exact t

variable {n i : Nat} {f : Field} {g : Rigid.Grid}

private theorem clipped_edge (hf : legal n f) (hi : 1 ≤ i) (he : i+4 ≤ n)
    (k : Fin 5) :
    let v := fun x j => f x (i+j-1)
    let m : Nat := (7 <<< k.val) >>> 1
    Rigid.bit (digits (v 0)) k.val = 1 →
      Rigid.pc (digits (v 0) &&& m) + Rigid.pc (digits (v 1) &&& m) ≤ 3 := by
  let v := fun x j => f x (i+j-1)
  let y := i+k.val-1
  let w := window f n 0 y
  have byx (x : Nat) (hx : x ≤ 1) (j : Nat) (hj : j ≤ 4) : v x j < 2 := by
    have t := hf x (i+j-1) (by omega) (by omega)
    unfold v
    omega
  have vals (x : Nat) (hx : x ≤ 1) (j : Nat) (hj : j ≤ 4) (a : Nat)
      (eq : y+a=i+j) : w (x+1) a = v x j := by
    unfold w window pad v
    rw [Nat.zero_add,eq,ite_eq_right (by omega)]
    rfl
  have bound (x : Nat) (hx : x ≤ 1) :
      clip (v x) k.val ≤ w (x+1) 0 + w (x+1) 1 + w (x+1) 2 := by
    unfold clip
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · split
        · omega
        · rw [vals x hx (k.val-1) (by omega) 0 (by unfold y;omega)]; omega
      · rw [vals x hx k.val (by omega) 1 (by unfold y;omega)]; omega
    · split
      · omega
      · rw [vals x hx (k.val+1) (by omega) 2 (by unfold y;omega)]; omega
  have a := read (v 0) (byx _ (by decide)) k
  have b := read (v 1) (byx _ (by decide)) k
  dsimp only
  rw [a.1,a.2,b.2]
  intro one
  have zy : y < n := by unfold y; omega
  have law := (hf 0 y (by omega) zy).resolve_left (fun u => Nat.zero_ne_one (u.symm.trans one))
  have cap : span n 0 = 2 := by simp [span,show 1<n by omega]
  have sy : span n y ≤ 3 := by unfold span;split <;> split <;> omega
  have t := law.2
  rw [cap] at t
  change 2*around w ≤ 2*span n y-1 at t
  have u : w 1 1 = 1 := (vals 0 (by decide) k.val (by omega) 1 (by unfold y;omega)).trans one
  have l := bound 0 (by decide)
  have r := bound 1 (by decide)
  simp only [Nat.reduceAdd] at l r
  unfold around at t
  omega

theorem edge (s : HH n g) (hi : 1 ≤ i) (he : i+4 ≤ n) :
    Pressure.Edge (Rigid.window (fun a b => g b a) (n+1) i) := by
  obtain ⟨f,hf,old⟩ := s.old
  have value (x : Nat) (hx : x ≤ 1) (j : Nat) (hj : j ≤ 4) :
      g (i+j) (n+3+x) = f x (i+j-1) := by
    have t := old x (i+j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at t
    exact t
  have line (x : Nat) (hx : x ≤ 1) :
      Rigid.mask (fun a b => g b a) (n+3+x) i = digits (fun j => f x (i+j-1)) := by
    have z : g i (n+3+x) = f x (i-1) := value x hx 0 (by decide)
    simp only [Rigid.mask,digits,Nat.add_zero,z]
    rw [value x hx 1 (by decide),value x hx 2 (by decide),
      value x hx 3 (by decide),value x hx 4 (by decide)]
  intro k
  change Rigid.bit (Rigid.mask (fun a b => g b a) (n+3+0) i) k.val = 1 → Rigid.pc
    (Rigid.mask (fun a b => g b a) (n+3+0) i &&& ((7 <<< k.val) >>> 1)) +
      Rigid.pc (Rigid.mask (fun a b => g b a) (n+3+1) i &&& ((7 <<< k.val) >>> 1)) ≤ 3
  rw [line 0 (by decide),line 1 (by decide)]
  exact clipped_edge hf hi he k

end GuardStrips.Anchor
