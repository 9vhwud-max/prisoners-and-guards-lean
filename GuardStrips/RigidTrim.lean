import GuardStrips.RigidWindow

/-!
# Saturation forces vertical periods divisible by five

The lists here are computed, not external witnesses. One pass of `trim`
removes candidates without matching left and right neighbours. A periodic
row of overlapping windows survives any finite number of these passes. In
the argument, two or four passes suffice; we need not assume convergence.
-/
namespace GuardStrips.Rigid

def zero (t : Tile) := checked t && decide (lhs t = rhs t)

def trim (s : List Tile) := s.filter fun t =>
  (s.any fun u => decide (Meets u t)) && (s.any fun v => decide (Meets t v))

def twice (s : List Tile) := trim (trim s)
def four (s : List Tile) := twice (twice s)

def appendRow (t : Tile) (v : Nat) : Tile := ⟨t.b,t.c,t.d,v⟩

def code (t : Tile) := t.a+32*t.b+1024*t.c+32768*t.d
def downRaw (s : List Tile) := four
  ((s.flatMap fun t => (List.range 32).map (appendRow t)).filter zero).eraseDups

def down (s : List Tile) :=
  (downRaw s).mergeSort (fun p q => decide (code p ≤ code q))

def start := twice (([10,21] : List Nat).flatMap fun a =>
    (List.range 32).flatMap fun c =>
      ((List.range 32).map fun d => Tile.mk a a c d).filter zero)

def stage : Nat → List Tile
  | 0 => start
  | k+1 => down (stage k)

-- Calculations involve lists of windows, not the numbers of windows alone.
theorem loops : stage 7 = stage 2 := by native_decide

theorem returns : (List.range 7).all (fun i =>
    decide (i%5=0) || (stage i).all fun t => !decide (HH t)) = true := by
  native_decide

variable {f : Grid} {L i : Nat} {s : List Tile}

def Seen (f : Grid) (i : Nat) (s : List Tile) := ∀ j, window f i j ∈ s

theorem Seen.trim (h : Seen f i s) (bin : Binary f) (pos : 0 < L) (px : PX f L) :
    Seen f i (Rigid.trim s) := by
  intro j
  apply List.mem_filter.mpr
  refine ⟨h j, Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · have eq : window f i (j+L-1+1) = window f i j := by
      rw [show j+L-1+1=j+L by omega, window_px px]
    apply List.any_eq_true.mpr
    refine ⟨_,h (j+L-1),decide_eq_true ?_⟩
    have e := window_meets bin i (j+L-1)
    rwa [eq] at e
  · exact List.any_eq_true.mpr ⟨_,h (j+1),decide_eq_true (window_meets bin i j)⟩

theorem Seen.twice (h : Seen f i s) (bin : Binary f) (pos : 0 < L) (px : PX f L) :
    Seen f i (Rigid.twice s) :=
  (h.trim bin pos px).trim bin pos px

theorem Seen.down (h : Seen f i s) (bin : Binary f) (pos : 0 < L)
    (px : PX f L) (ok : Law f) (sat : Tight f) :
    Seen f (i+1) (Rigid.down s) := by
  suffices q : Seen f (i+1) (downRaw s) from fun j => List.mem_mergeSort.mpr (q j)
  apply Seen.twice (bin := bin) (pos := pos) (px := px)
  apply Seen.twice (bin := bin) (pos := pos) (px := px)
  intro j
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  obtain ⟨_,_,_,hd,hcheck⟩ := ok (i+1) j
  refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨hcheck, decide_eq_true (sat _ _)⟩⟩
  exact List.mem_flatMap.mpr ⟨_,h j,List.mem_map.mpr
    ⟨_, List.mem_range.mpr hd, rfl⟩⟩

theorem start_seen (bin : Binary f) (pos : 0 < L) (px : PX f L)
    (ok : Law f) (sat : Tight f) (seam : Seam f) :
    Seen f 0 start := by
  apply Seen.twice (bin := bin) (pos := pos) (px := px)
  intro j
  obtain ⟨_,_,hc,hd,hcheck⟩ := ok 0 j
  obtain ⟨eq,alt⟩ := seam j
  have a : (window f 0 j).a ∈ ([10,21] : List Nat) := by simpa using alt
  refine List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr hc,List.mem_filter.mpr ⟨?_,?_⟩⟩⟩
  · apply List.mem_map.mpr
    refine ⟨_,List.mem_range.mpr hd,?_⟩
    congr 1
  · exact Bool.and_eq_true_iff.mpr ⟨hcheck, decide_eq_true (sat _ _)⟩

theorem seen_stage (bin : Binary f) (pos : 0 < L) (px : PX f L)
    (ok : Law f) (sat : Tight f) (seam : Seam f) (i : Nat) :
    Seen f i (stage i) := by
  induction i with
  | zero => exact start_seen bin pos px ok sat seam
  | succ k ih => exact ih.down bin pos px ok sat

theorem cycle (n : Nat) (lo : 2 ≤ n) : stage (n+5) = stage n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction m with
  | zero => exact loops
  | succ m ih => exact congrArg down ih

theorem can_return {t : Tile} (h : HH t) (i : Nat) (mem : t ∈ stage i) :
    i%5 = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 7
    · have e := List.all_eq_true.mp returns i (List.mem_range.mpr small)
      rcases Bool.or_eq_true_iff.mp e with v | v
      · exact of_decide_eq_true v
      · have z := List.all_eq_true.mp v t mem
        simp [h] at z
    · have e := cycle (i-5) (by omega)
      rw [Nat.sub_add_cancel (show 5 ≤ i by omega)] at e
      rw [e] at mem
      have := ih (i-5) (by omega) mem
      omega

/-- If a binary periodic plane is saturated everywhere and has two
consecutive identical alternating rows, any vertical period is a multiple of 5. -/
theorem period_five {d : Nat} (bin : Binary f) (pos : 0 < L) (ok : Law f)
    (px : PX f L) (py : PY f d) (seam : Seam f) (sat : Tight f) :
    d%5=0 := by
  have mem := seen_stage bin pos px ok sat seam d 0
  have eq := window_py py 0 0
  rw [Nat.zero_add] at eq
  rw [eq] at mem
  exact can_return (seam 0) d mem

end GuardStrips.Rigid