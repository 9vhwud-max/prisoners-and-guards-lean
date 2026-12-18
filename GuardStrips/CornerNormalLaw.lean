import GuardStrips.CornerNormalMap

/-! Local legality of the four reflected transplants. Near an inserted
site the entire 3×3 window, including its centre, comes from one and the
same source quadrant. Elsewhere the result is dominated by the target. -/
namespace GuardStrips.SquareHall.Normal
open Rings
set_option maxHeartbeats 2000000

def rev (e : Bool) (i : Nat) := if e then 2-i else i

private theorem reflected (e s : Bool) (u : Field) :
    around (fun i j => u (rev e i) (rev s j)) = around u := by
  cases e <;> cases s <;> simp [around,rev] <;> omega

theorem position {n x d z : Nat}
    (reg : 12 ≤ level n x ∧ 2*level n x+54 ≤ n)
    (l : z ≤ level n x+d+1) (r : level n x+d ≤ z+1) :
    ∃ a, 1≤a ∧ a+1<n ∧ ∀ i, i≤2 →
      let u := a+rev (high n x) i-1
      u≤x+2 ∧ x≤u+2 ∧ high n u=high n x ∧ level n u+d=z+i-1 := by
  refine ⟨if high n x then n-1-(z-d) else z-d,?_⟩
  unfold level at reg l r
  by_cases h : n≤2*x
  · simp only [high,h,decide_true,ite_true,rev,level]
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    rw [decide_eq_true_eq]
    omega
  · simp only [high,h,decide_false,Bool.false_eq_true,ite_false,rev,level]
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    rw [decide_eq_false_iff_not]
    omega

theorem dominated {n N x y a b : Nat} {f g : Field}
    (ok : legal n f) (hx : x<N) (hy : y<N) (ha : a<n) (hb : b<n)
    (deg : span n a * span n b ≤ span N x * span N y) (e s : Bool)
    (le : ∀ i j, i≤2 → j≤2 → window g N x y i j ≤ window f n a b (rev e i) (rev s j)) :
    g x y = 0 ∨ (g x y = 1 ∧ 2*around (window g N x y) ≤ span N x * span N y - 1) := by
  have mid := le 1 1 (by decide) (by decide)
  have one (w : Bool) : rev w 1 = 1 := by cases w <;> rfl
  rw [one,one] at mid
  unfold window pad at mid
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at mid
  have c : g x y ≤ f a b := mid
  have u : around (window g N x y) ≤ around (window f n a b) := by
    rw [← reflected e s (window f n a b)]
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have := ok a b ha hb
  omega

noncomputable def packed (n : Nat) (f : Field) :=
  plant n f (reference n) (reference (side n)) (pack n)

theorem packed_legal {n : Nat} {f : Field} (hn : 20 ≤ n) (g : Interior n f) :
    legal (side n) (packed n f) := by
  intro x y hx hy
  by_cases hit : ∃ p ∈ plus n f, x ≤ (pack n p).1+1 ∧ (pack n p).1 ≤ x+1 ∧
      y ≤ (pack n p).2+1 ∧ (pack n p).2 ≤ y+1
  · obtain ⟨p,hp,near⟩ := hit
    have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl hp))
    have loc := pack_NW h
    unfold NW at loc
    have x' : 0<x ∧ x+1<side n := by omega
    have y' : 0<y ∧ y+1<side n := by omega
    rw [pack_eq h] at near
    obtain ⟨a,l,r,A⟩ := position (g.add p hp).1 near.1 near.2.1
    obtain ⟨b,u,d,B⟩ := position (g.add p hp).2 near.2.2.1 near.2.2.2
    apply dominated g.ok hx hy (a:=a) (b:=b) (by omega) (by omega) _ (high n p.1) (high n p.2)
    · intro i j hi hj
      obtain ⟨l1,l2,l3,l4⟩ := A i hi
      obtain ⟨u1,u2,u3,u4⟩ := B j hj
      let q : Point := (a+rev (high n p.1) i-1,b+rev (high n p.2) j-1)
      have small (w : Bool) {k : Nat} (hk : k≤2) : rev w k ≤ 2 := by unfold rev; split <;> omega
      have i2 := small (high n p.1) hi
      have j2 := small (high n p.2) hj
      have m : q ∈ cells n := cells_mem.mpr ⟨by unfold q; simp only; omega,
        by unfold q; simp only; omega⟩
      have edge : close p q := ⟨l2,l1,u2,u1⟩
      have same := pack_agrees m (safe_of_near (g.add p hp) edge)
      have e := plant_image g.ok (BandRepair.repaired_legal n hn) (pack_inj hn) m same
      have shift : offset n q = offset n p := by
        unfold offset q
        simp only [l3,u3]
      rw [pack_eq m,shift] at e
      change packed n f (level n q.1+offset n p) (level n q.2+offset n p) = f q.1 q.2 at e
      unfold q at e
      simp only [l4,u4] at e
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact Nat.le_of_eq e
    · simp [span,show a≠0 by omega,show b≠0 by omega,show x≠0 by omega,
        show y≠0 by omega,r,d,x'.2,y'.2]
  · have base : legal (side n) (reference (side n)) :=
      BandRepair.repaired_legal _ (by unfold side;omega)
    apply dominated base hx hy hx hy (Nat.le_refl _) false false
    intro i j hi hj
    simp only [window,pad,rev,Bool.false_eq_true,ite_false]
    split
    · exact Nat.le_refl _
    unfold packed plant
    split
    · rename_i inList
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp inList
      exact False.elim (hit ⟨p,hp,by rw [eq]; simp only; omega⟩)
    split <;> omega

end GuardStrips.SquareHall.Normal
