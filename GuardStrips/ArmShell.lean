import GuardStrips.ArmMeasure

/-! Exact partition of an actual board into its measured corner bits,
its four straight intervals on each counted layer, and the free centre.
Rows take both endpoints; columns start one place later to avoid double
counting. No schedule or assumption on the phases enters this identity. -/
namespace GuardStrips.Arms
open Rings Band

private def run (n t : Nat) (a : Nat → Nat) : Nat :=
  ((List.range (n-2*t)).map fun i => a (t+i)).sum

private theorem run_ends (n t : Nat) (hn : 2*t+2 ≤ n) (a : Nat → Nat) :
    run n t a = a t + run n (t+1) a + a (n-1-t) := by
  let w := n-2*(t+1)
  change ((List.range (n-2*t)).map fun i => a (t+i)).sum =
    a t + ((List.range w).map fun i => a (t+1+i)).sum + a (n-1-t)
  rw [show n-2*t=w+1+1 by unfold w; omega,List.range_succ,List.range_succ_eq_map]
  have e : (fun i : Nat => a (t+i.succ)) = (fun i => a (t+1+i)) := by
    funext i
    rw [show t+i.succ = t+1+i by omega]
  have u : t+(w+1)=n-1-t := by unfold w; omega
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [u,e]

private theorem run_add (n t : Nat) (a b : Nat → Nat) :
    run n t (fun i => a i + b i) = run n t a + run n t b := by
  unfold run
  generalize n-2*t = w
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]
    omega

private theorem run_eq (n t : Nat) (a b : Nat → Nat)
    (h : ∀ i, t ≤ i → i+t < n → a i = b i) :
    run n t a = run n t b := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact h _ (by omega) (by omega)

def inner (n : Nat) (f : Field) (t : Nat) : Nat :=
  run n t fun y => run n t fun x => f x y

private theorem peel (n : Nat) (f : Field) (t : Nat) (hn : 2*t+2 ≤ n) :
    inner n f t = inner n f (t+1) +
      run n t (actual n f false false t) + run n t (actual n f false true t) +
      run n (t+1) (actual n f true false t) + run n (t+1) (actual n f true true t) := by
  unfold inner
  rw [run_ends n t hn]
  have part : run n (t+1) (fun y => run n t fun x => f x y) =
      run n (t+1) (fun y => f t y + run n (t+1) (fun x => f x y) + f (n-1-t) y) := by
    apply run_eq
    intro y _ _
    exact run_ends _ _ hn _
  rw [part, run_add,run_add]
  change _ = run n (t+1) (fun y => run n (t+1) (fun x => f x y)) +
    run n t (fun x => f x t) + run n t (fun x => f x (n-1-t)) +
    run n (t+1) (f t) + run n (t+1) (f (n-1-t))
  ac_rfl

private theorem strip (n : Nat) (g : Values) (v h : Bool) (t : Nat) (hn : 2*t+10 ≤ n) :
    let a := g v h t
    run n (t+1) a = line n g v h t +
      a (t+1) + a (t+2) + a (t+3) + a (t+4) +
      a (n-1-(t+1)) + a (n-1-(t+2)) + a (n-1-(t+3)) + a (n-1-(t+4)) := by
  have end_eq : run n (t+5) (g v h t) = line n g v h t := by
    unfold run line
    rw [show n-2*(t+5)=n-2*t-10 by omega]
  dsimp only
  rw [run_ends n (t+1) (by omega), run_ends n (t+2) (by omega),
      run_ends n (t+3) (by omega), run_ends n (t+4) (by omega),end_eq]
  ac_rfl

private theorem bit_count (n : Nat) (f : Field) (ok : legal n f) (e s : Bool)
    (t : Nat) (hn : 2*t+10 ≤ n) (i : Nat) (hi : i < 9) :
    ((trace n f e s t).val.testBit i).toNat = Band.view n f e s t i := by
  rw [trace_bit _ _ _ _ _ _ hi]
  have v : Band.view n f e s t i = 0 ∨ Band.view n f e s t i = 1 := by
    unfold Band.view
    dsimp only
    have x : (if e then n-1-(t+(i-4)) else t+(i-4)) < n := by split <;> omega
    have y : (if s then n-1-(t+(4-i)) else t+(4-i)) < n := by split <;> omega
    rcases ok _ _ x y with h|⟨h,_⟩ <;> omega
  rcases v with h|h <;> rw [h] <;> rfl

private theorem count_trace (n : Nat) (f : Field) (ok : legal n f) (e s : Bool)
    (t : Nat) (hn : 2*t+10 ≤ n) :
    let a := Band.view n f e s t
    pop (trace n f e s t) = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by
  have count (l : List Nat) (b : Nat → Bool) :
      l.countP b = (l.map fun i => (b i).toNat).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => cases h : b i <;> simp [h,ih,Nat.add_comm]
  dsimp only
  unfold pop
  rw [count, show List.range 9 = [0,1,2,3,4,5,6,7,8] by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    bit_count n f ok e s t hn 0 (by decide),bit_count n f ok e s t hn 1 (by decide),
    bit_count n f ok e s t hn 2 (by decide),bit_count n f ok e s t hn 3 (by decide),
    bit_count n f ok e s t hn 4 (by decide),bit_count n f ok e s t hn 5 (by decide),
    bit_count n f ok e s t hn 6 (by decide),bit_count n f ok e s t hn 7 (by decide),
    bit_count n f ok e s t hn 8 (by decide)]
  ac_rfl

theorem layer_partition (n : Nat) (f : Field) (ok : legal n f) (t : Nat) (hn : 2*t+10 ≤ n) :
    inner n f t = inner n f (t+1) + layer n (actual n f) t +
      four n f (fun u => pop (u t)) := by
  rw [peel _ _ _ (by omega),run_ends n t (by omega),run_ends n t (by omega)]
  simp only [strip n (actual n f) false false t hn,strip n (actual n f) false true t hn,
    strip n (actual n f) true false t hn,strip n (actual n f) true true t hn,
    layer,four,count_trace n f ok _ _ t hn]
  simp only [Band.view,actual,Bool.false_eq_true,↓reduceIte,Nat.reduceSub,Nat.add_zero]
  omega

theorem block_partition (n : Nat) (f : Field) (ok : legal n f) (j : Nat) (hn : 2*j+18 ≤ n) :
    inner n f j = inner n f (j+5) + block n (actual n f) j +
      four n f (fun u => mass (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4))) := by
  rw [layer_partition n f ok j (by omega),layer_partition n f ok (j+1) (by omega),
      layer_partition n f ok (j+2) (by omega),layer_partition n f ok (j+3) (by omega),
      layer_partition n f ok (j+4) (by omega)]
  simp only [block,four,mass,Nat.add_assoc,Nat.reduceAdd]
  ac_rfl

theorem fold_partition (n : Nat) (f : Field) (ok : legal n f) (j k : Nat)
    (hn : 2*j+10*k+20 ≤ n) :
    inner n f j = four n f (fun u => tally u j k) + fold n (actual n f) j k +
      inner n f (j+5*k) := by
  induction k generalizing j with
  | zero => simp [tally,fold,four]
  | succ k ih =>
    rw [block_partition n f ok j (by omega),ih (j+5) (by omega),
       show j+5+5*k=j+5*(k+1) by omega]
    simp only [fold,four,tally]
    omega

/-- The central s-by-s square is completely unconstrained by the arm schedule. -/
def core (n : Nat) (f : Field) := inner n f (5 * blocks n)

theorem partition (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    total n f = seams n f + amount n (actual n f) + core n f := by
  have h : 10*blocks n + 20 ≤ n := by unfold blocks; omega
  have eq := fold_partition n f ok 0 (blocks n) (by omega)
  rw [Nat.zero_add] at eq
  refine Eq.trans ?_ eq
  simp [total,inner,run]

private theorem run_le (n t c : Nat) (a : Nat → Nat)
    (h : ∀ x, t ≤ x → x+t < n → a x ≤ c) : run n t a ≤ (n-2*t)*c := by
  have aux (w : Nat) (hw : w ≤ n-2*t) :
      ((List.range w).map fun i => a (t+i)).sum ≤ w*c := by
    induction w with
    | zero => simp
    | succ w ih =>
      have := ih (by omega)
      have := h (t+w) (by omega) (by omega)
      simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul]
      omega
  exact aux _ (Nat.le_refl _)

theorem inner_le (n : Nat) (f : Field) (ok : legal n f) (t : Nat) :
    inner n f t ≤ (n-2*t)^2 := by
  rw [Nat.pow_two]
  apply run_le
  intro y _ hy
  conv => rhs; rw [← Nat.mul_one (n-2*t)]
  apply run_le
  intro x _ hx
  have := ok x y (by omega) (by omega)
  omega

theorem core_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    core n f ≤ (coreSide n)^2 := by
  have eq : n-2*(5*blocks n) = coreSide n := by have := split_side n hn; omega
  have h := inner_le n f ok (5*blocks n)
  rw [eq] at h
  exact h

theorem excess_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    excess n f ≤ distance n f p := by
  have ht := partition n hn f ok
  have hc := core_le n hn f ok
  have ha := amount_actual_le n hn f ok p
  unfold excess
  omega

end GuardStrips.Arms
