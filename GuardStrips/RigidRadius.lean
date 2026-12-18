import GuardStrips.RigidCylinder

/-!
# A finite obstruction to saturation

Each simultaneous pruning pass consumes one column at each end of the
interval. The starting test uses two passes; a vertical step uses four.
No horizontal periodicity is needed for the local obstruction itself.
-/

namespace GuardStrips.Rigid

variable {f : Grid} {d h L a b r i : Nat} {s : List Tile}

private def BandSeen (f : Grid) (a b r i : Nat) (s : List Tile) : Prop :=
  ∀ j, a+r ≤ j → j+r ≤ b → window f i j ∈ s

private theorem BandSeen.step (e : BandSeen f a b r i s) (bin : Binary f) :
    BandSeen f a b (r+1) i (trim s) := by
  intro j lo hi
  apply List.mem_filter.mpr
  refine ⟨e j (by omega) (by omega), Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.any_eq_true.mpr
    refine ⟨_,e (j-1) (by omega) (by omega),decide_eq_true ?_⟩
    have p := window_meets bin i (j-1)
    rwa [Nat.sub_add_cancel (by omega)] at p
  · exact List.any_eq_true.mpr ⟨_,e (j+1) (by omega) (by omega),
      decide_eq_true (window_meets bin i j)⟩

private theorem band_stage (bin : Binary f) (ok : Law f) (seam : Seam f)
    (sat : ∀ k j, k ≤ d → a ≤ j → j ≤ b → lhs (window f k j) = rhs (window f k j))
    (i : Nat) (le : i ≤ d) : BandSeen f a b (4*i+2) i (stage i) := by
  induction i with
  | zero =>
    rw [stage,start]
    apply BandSeen.step (bin := bin)
    apply BandSeen.step (bin := bin)
    intro j lo hi
    obtain ⟨_,_,hc,hd,hcheck⟩ := ok 0 j
    obtain ⟨eq,alt⟩ := seam j
    have ha : (window f 0 j).a ∈ ([10,21] : List Nat) := by simpa using alt
    refine List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr hc,List.mem_filter.mpr ⟨?_,?_⟩⟩⟩
    · apply List.mem_map.mpr
      refine ⟨_,List.mem_range.mpr hd,?_⟩
      congr 1
    · exact Bool.and_eq_true_iff.mpr ⟨hcheck, decide_eq_true (sat 0 j le lo hi)⟩
  | succ k ih =>
    specialize ih (by omega)
    rw [show 4*(k+1)+2=4*k+2+4 by omega,stage,down]
    suffices q : BandSeen f a b (4*k+2+4) (k+1) (downRaw (stage k)) from
      fun j lo hi => List.mem_mergeSort.mpr (q j lo hi)
    apply BandSeen.step (bin := bin)
    apply BandSeen.step (bin := bin)
    apply BandSeen.step (bin := bin)
    apply BandSeen.step (bin := bin)
    intro j lo hi
    apply List.mem_eraseDups.mpr
    apply List.mem_filter.mpr
    obtain ⟨_,_,_,hd,hcheck⟩ := ok (k+1) j
    refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨hcheck,
      decide_eq_true (sat _ _ le (by omega) (by omega))⟩⟩
    exact List.mem_flatMap.mpr ⟨_,ih j lo hi,List.mem_map.mpr
      ⟨_,List.mem_range.mpr hd,rfl⟩⟩

/-- For a vertical period not divisible by five, each set of 8d+5 consecutive
window starts contains positive slack somewhere in the vertical period. -/
theorem localized_defect (bin : Binary f) (ok : Law f) (py : PY f d)
    (seam : Seam f) (bad : d%5 ≠ 0) (a : Nat) :
    ∃ i j, i < d ∧ j < 8*d+5 ∧ 0 < slack (window f i (a+j)) := by
  apply Classical.byContradiction
  intro none
  have same (j : Nat) : window f d j = window f 0 j := by simpa using window_py py 0 j
  have eq (i j : Nat) (hi : i < d) (lo : a ≤ j) (up : j ≤ a+8*d+4) :
      lhs (window f i j) = rhs (window f i j) := by
    have p : ¬0 < slack (window f i (a+(j-a))) :=
      fun e => none ⟨i,j-a,hi,by omega,e⟩
    rw [Nat.add_sub_of_le lo,slack] at p
    have := local_bound _ (ok i j)
    omega
  have sat (i j : Nat) (hi : i ≤ d) (lo : a ≤ j) (up : j ≤ a+8*d+4) :
      lhs (window f i j) = rhs (window f i j) := by
    rcases Nat.lt_or_eq_of_le hi with hlt|rfl
    · exact eq i j hlt lo up
    · rw [same]
      exact eq 0 j (by omega) lo up
  have m := band_stage bin ok seam sat d (Nat.le_refl _) (a+4*d+2) (by omega) (by omega)
  rw [same] at m
  exact bad (can_return (seam _) d m)

private theorem incr (n : Nat) (g : Nat → Nat) : sum (n+1) g = sum n g + g n := by
  simp [sum,List.range_succ]

private theorem plus (n : Nat) (g k : Nat → Nat) :
    sum n (fun i => g i + k i) = sum n g + sum n k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [incr, incr n g, incr n k, ih]; omega

private theorem rotSum {n : Nat} {g : Nat → Nat} (p : ∀ i, g (i+n) = g i)
    (k : Nat) : sum n (fun i => g (i+k)) = sum n g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e (m : Nat) : sum m (fun i => g (i+(k+1))) + g k =
        sum m (fun i => g (i+k)) + g (k+m) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [incr, incr m,show m+(k+1)=k+(m+1) by omega,Nat.add_comm m k]
        omega
    specialize e n
    rw [ih,p] at e
    omega

private theorem sum_empty (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [incr,ih]

private theorem sum_swap (g : Grid) (n m : Nat) :
    sum n (fun i => sum m (g i)) = sum m (fun j => sum n (fun i => g i j)) := by
  induction n with
  | zero => exact (sum_empty m).symm
  | succ n ih => simp only [incr,plus,ih]

private theorem cover {g : Nat → Nat} {w : Nat} (p : ∀ i, g (i+L) = g i)
    (pos : ∀ i, 0 < sum w (fun j => g (i+j))) : L ≤ w * sum L g := by
  have many (n : Nat) : n ≤ sum n (fun i => sum w (fun j => g (i+j))) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [incr]
      have := pos n
      omega
  have e (k : Nat) : sum L (fun i => sum k (fun j => g (i+j))) = k * sum L g := by
    induction k with
    | zero => rw [Nat.zero_mul]; exact sum_empty L
    | succ k ih => simp only [incr,plus,rotSum p,ih,Nat.succ_mul]
  rw [← e]
  exact many L

/-- Counting all cyclic intervals, including repeated starts for small periods. -/
theorem periodic_gap (bin : Binary f) (ok : Law f) (px : PX f L) (py : PY f d)
    (seam : Seam f) (bad : d%5 ≠ 0) :
    L ≤ (8*d+5) * (624*(d*L) - 1040*total d L f) := by
  let cost (i j : Nat) := slack (window f i j)
  let col (j : Nat) := sum d fun i => cost i j
  have period (j : Nat) : col (j+L) = col j := by
    simp only [col,cost,window_px px]
  have pos (a : Nat) : 0 < sum (8*d+5) (fun j => col (a+j)) := by
    obtain ⟨i,j,hi,hj,e⟩ := localized_defect bin ok py seam bad a
    exact Nat.lt_of_lt_of_le e (Nat.le_trans (point (fun x => cost x (a+j)) hi)
      (point (fun y => col (a+y)) hj))
  have e : 624*(d*L) - 1040*total d L f = total d L cost := by
    have eq := balance bin ok px py
    unfold cost
    omega
  rw [e,total,sum_swap]
  exact cover period pos

/-- The explicit deficit for a cylinder of inadmissible height. -/
theorem cylinder_gap (hh : 2 ≤ h) (hw : 3 ≤ L) (cy : Cylinder f h L)
    (bad : h%5 ≠ 3) :
    L ≤ 208*(8*h+21)*((3*h+1)*L - 5*total h L f) := by
  have p := periodic_gap (withSeam.bin cy 0) (withSeam.law hh hw cy 0)
    (withSeam.px cy 0) (withSeam.py f h 0) (withSeam.hh f h 0) (by omega)
  rw [withSeam.count cy 0,show 8*(h+2)+5=8*h+21 by omega] at p
  have e : 624*((h+2)*(L+L))-1040*(2*total h L f+(L+L)) =
      416*((3*h+1)*L-5*total h L f) := by
    simp only [Nat.mul_sub, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [e,← Nat.mul_assoc,Nat.mul_comm (8*h+21),Nat.mul_assoc] at p
  rw [Nat.mul_assoc]
  omega

end GuardStrips.Rigid
