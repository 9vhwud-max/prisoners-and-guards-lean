import GuardStrips.FluxSharp

/-!
# Sharpness at asymptotically optimal density

Plant the ribbons on any legal board after clearing a six-offset
neighbourhood of both diagonals. The loss is at most 26 per row.
This yields O(n) loss from a true optimum, not o(n).
-/
namespace GuardStrips.Band.Flux
open Rings

def band (q x y : Nat) : Prop := depth q x ≤ depth q y + 6 ∧ depth q y ≤ depth q x + 6
instance (q x y : Nat) : Decidable (band q x y) := by unfold band; infer_instance

def overlay (q : Nat) (g : Field) : Field := fun x y =>
  if band q x y then ribbons q x y else g x y

private theorem near {q x y u v : Nat}
    (adjx : x ≤ u+1 ∧ u ≤ x+1) (adjy : y ≤ v+1 ∧ v ≤ y+1)
    (occ : ribbons q x y ≠ 0) : band q u v := by
  have h : depth q x ≤ depth q y+4 ∧ depth q y ≤ depth q x+4 := by
    unfold ribbons crop tile at occ
    split at occ
    · split at occ <;> omega
    · contradiction
  unfold band
  unfold depth at *
  omega

private theorem transfer {n x y : Nat} {f g : Field} (ok : legal n f)
    (hx : x < n) (hy : y < n) (eq : g x y = f x y)
    (le : ∀ u v, x ≤ u+1 ∧ u ≤ x+1 → y ≤ v+1 ∧ v ≤ y+1 → g u v ≤ f u v) :
    g x y = 0 ∨ (g x y = 1 ∧ 2*around (window g n x y) ≤ span n x * span n y - 1) := by
  rw [eq]
  rcases ok x y hx hy with z|⟨occ,h⟩
  · exact .inl z
  have L (i j : Fin 3) : window g n x y i.val j.val ≤ window f n x y i.val j.val := by
    unfold window pad
    split
    · exact Nat.le_refl _
    · exact le _ _ (by omega) (by omega)
  have A : around (window g n x y) ≤ around (window f n x y) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (L 0 0) (L 1 0)) (L 2 0))
        (L 0 1)) (L 2 1)) (L 0 2)) (L 1 2)) (L 2 2)
  exact .inr ⟨occ,by omega⟩

theorem overlay_legal (q : Nat) (g : Field) (ok : legal (side q) g) :
    legal (side q) (overlay q g) := by
  intro x y hx hy
  by_cases inBand : band q x y
  · by_cases z : ribbons q x y = 0
    · exact .inl (by simp [overlay,inBand,z])
    refine transfer (ribbons_legal q) hx hy (by simp [overlay,inBand]) ?_
    intro u v a b
    rw [overlay,ite_eq_left (near a b z)]
    exact Nat.le_refl _
  · refine transfer ok hx hy (by simp [overlay,inBand]) ?_
    intro u v a b
    rw [overlay]
    split
    · have z : ribbons q u v = 0 := by
        apply Classical.byContradiction
        intro nz
        exact inBand (near ⟨a.2,a.1⟩ ⟨b.2,b.1⟩ nz)
      omega
    · exact Nat.le_refl _

private def sumTo (k : Nat) (v : Nat → Nat) := ((List.range k).map v).sum

private theorem more (k : Nat) (v : Nat → Nat) :
    sumTo (k+1) v = sumTo k v + v k := by simp [sumTo,List.range_succ]

/-- Quota increases at every possible index within six cells of u. -/
private def quota (u x : Nat) := min 13 (x+6-u)

private theorem row (q : Nat) (g : Field) (ok : legal (side q) g)
    (y : Nat) (hy : y < side q) :
    sumTo (side q) (fun x => g x y) ≤ sumTo (side q) (fun x => overlay q g x y) + 26 := by
  let a := depth q y
  let b := side q-1-a
  have u : a < side q := by unfold a depth; omega
  have aux (k : Nat) (hk : k ≤ side q) :
      sumTo k (fun x => g x y) ≤ sumTo k (fun x => overlay q g x y) + quota a k + quota b k := by
    induction k with
    | zero => simp [sumTo]
    | succ k ih =>
      have prev := ih (by omega)
      rw [more,more]
      have bit := ok k y (by omega) hy
      rw [overlay]
      unfold quota at *
      split
      · rename_i h
        change depth q k ≤ a+6 ∧ a ≤ depth q k+6 at h
        unfold depth at h
        unfold b at *
        omega
      · omega
  have := aux (side q) (Nat.le_refl _)
  unfold quota at *
  omega

theorem overlay_loss (q : Nat) (g : Field) (ok : legal (side q) g) :
    total (side q) g ≤ total (side q) (overlay q g) + 26 * side q := by
  have aux (k : Nat) (hk : k ≤ side q) :
      sumTo k (fun y => sumTo (side q) (fun x => g x y)) ≤
      sumTo k (fun y => sumTo (side q) (fun x => overlay q g x y)) + 26*k := by
    induction k with
    | zero => simp [sumTo]
    | succ k ih =>
      have := ih (by omega)
      have := row q g ok k (by omega)
      rw [more,more]
      omega
  exact aux _ (Nat.le_refl _)

private theorem read_overlay (q : Nat) (g : Field) (e s : Bool)
    (t : Nat) (ht : t ≤ 15*q+6) :
    trace (side q) (overlay q g) e s t = trace (side q) (ribbons q) e s t := by
  have axis (x : Nat) (hx : x ≤ 15*q+10) (a : Bool) :
      depth q (if a then side q-1-x else x) = x := by
    unfold depth side; split <;> omega
  have entries (i : Nat) (hi : i ∈ List.range 9) :
      view (side q) (overlay q g) e s t i = view (side q) (ribbons q) e s t i := by
    have := List.mem_range.mp hi
    dsimp only [view]
    rw [overlay,ite_eq_left]
    unfold band
    rw [axis _ (by omega),axis _ (by omega)]
    omega
  have eq : ((List.range 9).map fun i => decide (view (side q) (overlay q g) e s t i = 1)) =
      ((List.range 9).map fun i => decide (view (side q) (ribbons q) e s t i = 1)) := by
    apply List.map_congr_left
    intro i hi
    rw [entries i hi]
  apply Fin.ext
  exact congrArg (fun l : List Bool => (BitVec.ofBoolListLE l).toNat) eq

theorem seam_overlay (q : Nat) (g : Field) : seams (side q) (overlay q g) = 360*q := by
  have aux (e s : Bool) (j k : Nat) (hk : j+5*k ≤ 15*q+5) :
      tally (trace (side q) (overlay q g) e s) j k =
      tally (trace (side q) (ribbons q) e s) j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [tally,tally,ih _ (by omega)]
      rw [read_overlay q g e s j (by omega),read_overlay q g e s (j+1) (by omega),
        read_overlay q g e s (j+2) (by omega),read_overlay q g e s (j+3) (by omega),
        read_overlay q g e s (j+4) (by omega)]
  have h (e s : Bool) := aux e s 0 (blocks (side q)) (by rw [blocks_side]; omega)
  rw [← seam_ribbons]
  simp only [seams,four,h]

/-- For sharpness any O(1) denseEndpoint allowance suffices. Using only the
byte width avoids depending on the older native potential certificate. -/
private theorem denseEndpoint (n : Nat) (f : Field) (t : Nat) : boundary n f t ≤ 1020 := by
  have u (e s : Bool) : potential (trace n f e s) t < 256 := Nat.mod_lt _ (by decide)
  have := u false false
  have := u true false
  have := u false true
  have := u true true
  simp only [boundary,four]
  omega

theorem dense_sharp (a b C N : Nat) (small : a < 7*b) :
    ∃ n f, 20 ≤ n ∧ N ≤ n ∧ legal n f ∧ Digits.square n ≤ total n f + 26*n ∧
      b*(212*blocks n) + a*breaks n f + C < b*(2*seams n f) ∧
      b*under n f + a*breaks n f + C < b*over n f := by
  let q := 1232*b+4*a+C+N+1
  have gap : a*q+q ≤ 7*(b*q) := by
    have h := Nat.mul_le_mul_right q small
    rw [Nat.succ_mul,Nat.mul_assoc] at h
    exact h
  have big : 1232*b+4*a+C < q := by unfold q; omega
  have room : N ≤ q := by unfold q; omega
  let n := side q
  obtain ⟨g,ok,opt⟩ := (exact_square n (by unfold n side; omega)).2
  let f := overlay q g
  have base : b*(212*blocks n) + a*breaks n f + C + b*1020 < b*(2*seams n f) := by
    have bound := Nat.mul_le_mul_left a (breaks_count n f)
    have k : blocks n = 3*q+1 := blocks_side q
    have count : seams n f = 360*q := seam_overlay q g
    rw [k,count,Nat.mul_left_comm b 212,Nat.mul_add b,Nat.mul_left_comm b 3,
      Nat.mul_left_comm b 2,Nat.mul_left_comm b 360,Nat.mul_comm b 1020,Nat.mul_one]
    rw [k,Nat.mul_left_comm a 4,Nat.mul_add a,Nat.mul_left_comm a 3,Nat.mul_one] at bound
    omega
  refine ⟨n,f,by unfold n side; omega,by unfold n side; omega,overlay_legal q g ok,?_,by omega,?_⟩
  · rw [← opt]
    exact overlay_loss q g ok
  have bal := congrArg (fun x => b*x) (seam_balance n f)
  simp only [Nat.mul_add] at bal
  have := Nat.mul_le_mul_left b (denseEndpoint n f (5*blocks n))
  omega

end GuardStrips.Band.Flux
