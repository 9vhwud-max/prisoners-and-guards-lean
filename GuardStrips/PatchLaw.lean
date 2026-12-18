import GuardStrips.Coupon
import GuardStrips.PatchCount

/-! Transplant the supported changes, not an entire copy of the
small board. King windows meeting additions are genuine interior
windows; other windows can only have lost occupants. -/
namespace GuardStrips.SquareHall
open Rings
variable {n N t : Nat} {f b : Field}
set_option maxHeartbeats 1200000

private theorem local_coord {x z : Nat} (big : n+20*t ≤ N)
    (reg : 12 ≤ level n x ∧ 2*level n x + 54 ≤ n)
    (lo : z ≤ shove n N t x + 1) (hi : shove n N t x ≤ z + 1) :
    ∃ a, 1 ≤ a ∧ a+1 < n ∧ 1 ≤ z ∧ z+1 < N ∧
      ∀ i, i ≤ 2 → a+i-1 ≤ x+2 ∧ x ≤ a+i-1+2 ∧
        shove n N t (a+i-1) = z+i-1 := by
  refine ⟨x+z-shove n N t x,?_⟩
  unfold level at reg
  unfold shove at *
  split at lo <;> rename_i h
  all_goals
    simp only [h,ite_true,ite_false] at hi ⊢
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    intro i h2
    split <;> omega

private theorem midpoint {d x y : Nat} (g : Field) (a : x<d) (c : y<d) :
    window g d x y 1 1 = g x y := by
  simp only [window,pad,ite_eq_right (show ¬(x+1=0 ∨ d<x+1 ∨ y+1=0 ∨ d<y+1) by omega)]
  rfl

private theorem by_parent {x y i j : Nat} {f g : Field} (ok : legal n f)
    (hx : x < N) (hy : y < N) (hi : i < n) (hj : j < n)
    (size : span n i * span n j ≤ span N x * span N y)
    (l : ∀ u v, u ≤ 2 → v ≤ 2 → window g N x y u v ≤ window f n i j u v) :
    g x y = 0 ∨ (g x y = 1 ∧ 2*around (window g N x y) ≤ span N x * span N y - 1) := by
  have a := l 1 1 (by omega) (by omega)
  rw [midpoint _ hx hy,midpoint _ hi hj] at a
  have d : around (window g N x y) ≤ around (window f n i j) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact l _ _ (by decide) (by decide)
  have := ok i j hi hj
  omega

theorem plant_legal (hn : 20 ≤ n) (big : n+20*t ≤ N)
    (g : Interior n f) (ok : legal N b)
    (same : ∀ q ∈ cells n, safe n q →
      b (scatter n N t q).1 (scatter n N t q).2 = reference n q.1 q.2) :
    legal N (plant n f (reference n) b (scatter n N t)) := by
  let J := scatter n N t
  let h := plant n f (reference n) b J
  intro x y hx hy
  by_cases insert : ∃ p ∈ plus n f,
      x ≤ (J p).1+1 ∧ (J p).1 ≤ x+1 ∧ y ≤ (J p).2+1 ∧ (J p).2 ≤ y+1
  · obtain ⟨p,hp,l,r,u,d⟩ := insert
    have reg := g.add p hp
    obtain ⟨a,al,ar,xl,xr,A⟩ := local_coord big reg.1 l r
    obtain ⟨c,cl,cr,yl,yr,B⟩ := local_coord big reg.2 u d
    apply by_parent g.ok hx hy (i:=a) (j:=c) (by omega) (by omega)
    · simp [span,show a≠0 by omega,ar,show c≠0 by omega,cr,show x≠0 by omega,xr,
        show y≠0 by omega,yr]
    intro i j hi hj
    let q : Point := (a+i-1,c+j-1)
    have mem : q ∈ cells n := cells_mem.mpr ⟨by unfold q; simp; omega,by unfold q; simp; omega⟩
    obtain ⟨a1,a2,a3⟩ := A i hi
    obtain ⟨c1,c2,c3⟩ := B j hj
    have near : close p q := ⟨a2,a1,c2,c1⟩
    have e := plant_image g.ok (BandRepair.repaired_legal n hn) (scatter_inj big) mem
      (same q mem (safe_of_near reg near))
    change h (shove n N t (a+i-1)) (shove n N t (c+j-1)) = f (a+i-1) (c+j-1) at e
    rw [a3,c3] at e
    unfold window pad
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact Nat.le_of_eq e
  · apply by_parent ok hx hy hx hy (Nat.le_refl _)
    intro i j hi hj
    unfold window pad
    split
    · exact Nat.le_refl _
    unfold plant
    split
    · rename_i e
      obtain ⟨p,hp,hj'⟩ := List.mem_map.mp e
      have a : (J p).1 = x+i-1 := congrArg Prod.fst hj'
      have c : (J p).2 = y+j-1 := congrArg Prod.snd hj'
      exact False.elim (insert ⟨p,hp,by omega,by omega,by omega,by omega⟩)
    split <;> omega

end GuardStrips.SquareHall
