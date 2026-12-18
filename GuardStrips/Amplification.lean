import GuardStrips.PatchLaw
import GuardStrips.BulkLimit

/-! Finite witnesses for a linear gain. The two reflections in each
source square are translated independently. An old copy and a future
copy are automatically separated by their depths. -/
namespace GuardStrips.SquareHall
open Rings Arms
variable {n N k : Nat} {f : Field}

noncomputable def copies (n N : Nat) (f : Field) : Nat → Field
  | 0 => reference N
  | i+1 => plant n f (reference n) (copies n N f i) (scatter n N (n*i))

private theorem untouched (n N : Nat) (f : Field) (j i : Nat)
    (big : n+20*(n*j) ≤ N) (ord : i ≤ j) (p : Point) (mem : p ∈ cells n) :
    let q := scatter n N (n*j) p
    copies n N f i q.1 q.2 = reference N q.1 q.2 := by
  dsimp only
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copies]
    apply Eq.trans _ (ih (by omega))
    apply plant_outside
    intro a h eq
    have ax := (cells_mem.mp (change_mem h)).1
    have px := (cells_mem.mp mem).1
    have jump := Nat.mul_le_mul_left n ord
    rw [Nat.mul_succ] at jump
    have fromleft := scatter_level (n:=n) (N:=N) (t:=n*i) (by omega) ax
    have toright := scatter_level big px
    have coord : shove n N (n*i) a.1 = shove n N (n*j) p.1 := congrArg Prod.fst eq
    rw [coord,toright] at fromleft
    unfold level at fromleft
    omega

theorem repeat_coupon (hn : 20 ≤ n) (h : Interior n f)
    (big : n+20*(n*k) ≤ N) (par : n%2=N%2) :
    legal N (copies n N f k) ∧
    total N (copies n N f k) + k * total n (reference n) =
      total N (reference N) + k * total n f := by
  induction k with
  | zero =>
    rw [copies,Nat.zero_mul,Nat.zero_mul]
    exact ⟨BandRepair.repaired_legal N (by omega),rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at big
    have room : n+20*(n*k) ≤ N := by omega
    obtain ⟨ok,c⟩ := ih room
    have same (q : Point) (mem : q ∈ cells n) (safeq : safe n q) :
        copies n N f k (scatter n N (n*k) q).1 (scatter n N (n*k) q).2 =
        reference n q.1 q.2 :=
      (untouched n N f k k room (by omega) q mem).trans (scatter_agrees room par mem safeq)
    have count := plant_count h.ok (BandRepair.repaired_legal n hn) ok (scatter_inj room)
      (fun a ha => ⟨scatter_inside room (change_mem ha),same a (change_mem ha) (h.support _ ha)⟩)
    rw [copies,Nat.succ_mul,Nat.succ_mul]
    refine ⟨plant_legal hn room h ok same,?_⟩
    unfold reference at c ⊢
    omega

theorem amplified (c : Coupon n f) (big : n+20*(n*k) ≤ N) (par : n%2=N%2) :
    total N (reference N) + k*(total n f-total n (reference n)) ≤ Digits.square N ∧
    3*N^2+N+5*k ≤ 5*Digits.square N+34 := by
  obtain ⟨hn,h,g⟩ := c
  obtain ⟨ok,eq⟩ := repeat_coupon hn h big par
  have a := (exact_square N (by omega)).1 _ ok
  have b := Nat.mul_le_mul_left k (show total n (reference n)+1 ≤ total n f by omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  have p : 3*N^2+N = 5*total N (reference N) + Corner.adjustment (N%20) :=
    BandRepair.repaired_count N (by omega)
  have := Corner.adjustment_le N
  rw [Nat.mul_sub]
  omega

theorem fifth_stable (h : Fifth Digits.square) : Stable := by
  intro n f c
  obtain ⟨L,A⟩ := h (20*n+1)
  let k := L + n + 40
  let N := n+20*(n*k)
  have b : N%2=n%2 := by unfold N; omega
  have high := (amplified (k:=k) (N:=N) c (Nat.le_refl _) b.symm).2
  have kbig : L ≤ k := by unfold k; omega
  have np := Nat.mul_le_mul_right k (show 1 ≤ n by have := c.1; omega)
  have lo := (A N (by unfold N; omega)).1
  have kl : 40 ≤ k := by unfold k; omega
  have e : k ≤ 5*Digits.square N-(3*N^2+N) := by omega
  have up := Nat.le_trans (Nat.mul_le_mul_left (20*n+1) e) lo
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at up
  unfold N at up
  have : n < k := by unfold k; omega
  omega

/-- A stable reference forces a quadratic area cost for a large gain.
The scale m is arbitrary; it is not a hidden asymptotic parameter. -/
theorem stable_scale (s : Stable) (hn : 20 ≤ n) (ok : legal n f) (m : Nat) (hm : 0 < m) :
    m * (total n f - (total n (reference n)+4992*m+8424)) ≤ (plus n f).length := by
  obtain ⟨g,hg,b,h⟩ := compress hn ok m hm
  have := stable_belt s hn hg b
  exact Nat.le_trans (Nat.mul_le_mul_left m (by omega)) h

theorem stable_area (s : Stable) (hn : 20 ≤ n) (ok : legal n f) :
    (total n f - (total n (reference n)+13416))^2 ≤ 19968*(plus n f).length := by
  let d := total n f - (total n (reference n)+13416)
  let m := d/9984+1
  have a : d ≤ 9984*m := by unfold m; omega
  have b : d ≤ 2*(total n f - (total n (reference n)+4992*m+8424)) := by
    unfold m d; omega
  have e := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm] at e
  rw [Nat.pow_two]
  exact Nat.le_trans e (Nat.mul_le_mul_left 19968 (stable_scale s hn ok m (by unfold m; omega)))

/-- Exact structural reduction: global asymptotics are equivalent to the
absence of a finite portable gain AND existence of a macroscopically
aligned near-optimizer. Neither condition is assumed as a theorem. -/
theorem fifth_iff_stable_sparse :
    Fifth Digits.square ↔ Stable ∧
      ∃ F, Near F ∧ SmallArea (fun n => (plus n (F n)).length) := by
  constructor
  · intro h
    have lo : Small (fun n => 5*Digits.square n-(3*n^2+n)) := by
      intro c
      obtain ⟨N,H⟩ := h c
      exact ⟨N,fun n hn => (H n hn).1⟩
    refine ⟨fifth_stable h,reference,⟨fun n hn => BandRepair.repaired_legal n hn,?_⟩,?_⟩
    · apply small_dom lo 6 1
      intro n hn
      have := BandRepair.repaired_count n hn
      have := Corner.adjustment_le n
      unfold reference
      omega
    · intro c
      refine ⟨0,fun n _ => ?_⟩
      have e : plus n (reference n) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq
        have := extras_mem.mp hq
        omega
      simp [e]
  · rintro ⟨s,F,h,a⟩
    apply fifth_transfer F h a
    intro G w good u b
    refine small_dom u 312 624 ?_
    intro n hn
    have := stable_belt s hn (good.1 n hn) (b n hn)
    omega

end GuardStrips.SquareHall
