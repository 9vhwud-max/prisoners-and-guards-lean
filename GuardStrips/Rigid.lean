import GuardStrips.RigidSum

/-!
# A second rigidity test: horizontal periods

Insert an HH seam in two opposite phases. If both completions are tight,
the first five non-seam rows have forced form F E F H H. In particular
the original strip cannot have odd horizontal period. No cylinder of
height 3 is excluded: there the fourth and fifth rows are a new seam.
-/
namespace GuardStrips.Rigid

/-- Compare two HH completions. We need just two shared rows to force
the shape, and a period of row 5 to exclude odd circumferences. -/
structure Phases (f g : Grid) : Prop where
  first : Seam f
  second : Seam g
  opposite : ∀ j, mask f 0 j ≠ mask g 0 j
  sameA : ∀ j, f 2 j = g 2 j
  sameB : ∀ j, f 3 j = g 3 j

/-- Encode the middle pair as a repeated pair, so that horizontal
overlap is exactly the same predicate `Meets` as in the first test. -/
def both : List Tile := twice ((List.range 32).flatMap fun u =>
  ((List.range 32).filter fun v =>
      zero ⟨10,10,u,v⟩ && zero ⟨21,21,u,v⟩).map fun v => ⟨u,v,u,v⟩)

def topTwo : List Tile := [⟨10,10,31,0⟩,⟨21,21,31,0⟩]

def Stripe (t : Tile) := t.a = 0 ∧ t.b = 31 ∧ t.c = t.d ∧ (t.c=10 ∨ t.c=21)
instance (t : Tile) : Decidable (Stripe t) := by unfold Stripe; infer_instance

theorem common_rows : both = [⟨31,0,31,0⟩] := by native_decide
theorem checked_three :
    (down (down (down topTwo))).all (fun t => decide (Stripe t)) = true := by
  native_decide

variable {f g : Grid} {L : Nat}

private def duplicate (f : Grid) : Grid := fun i => f (2+i%2)

private theorem both_mem (ph : Phases f g) (ok : Law f) (ok' : Law g)
    (sat : Tight f) (sat' : Tight g) (j : Nat) :
    window (duplicate f) 0 j ∈ ((List.range 32).flatMap fun u =>
      ((List.range 32).filter fun v =>
       zero ⟨10,10,u,v⟩ && zero ⟨21,21,u,v⟩).map fun v => Tile.mk u v u v) := by
  obtain ⟨_,_,hc,hd,_⟩ := ok 0 j
  have bothok (r : Grid) (hr : Law r) (hs : Tight r) (z : Seam r) :
      zero ⟨mask r 0 j,mask r 0 j,mask r 2 j,mask r 3 j⟩ = true := by
    have e : mask r 0 j = mask r 1 j := (z j).1
    have y : zero (window r 0 j) = true :=
      Bool.and_eq_true_iff.mpr ⟨(hr _ _).2.2.2.2, decide_eq_true (hs _ _)⟩
    change zero ⟨mask r 0 j,mask r 1 j,mask r 2 j,mask r 3 j⟩ = true at y
    rwa [← e] at y
  have y := bothok f ok sat ph.first
  have z := bothok g ok' sat' ph.second
  have e2 : mask f 2 j = mask g 2 j := by simp only [mask,ph.sameA]
  have e3 : mask f 3 j = mask g 3 j := by simp only [mask,ph.sameB]
  rw [← e2,← e3] at z
  refine List.mem_flatMap.mpr ⟨mask f 2 j,List.mem_range.mpr hc,
    List.mem_map.mpr ⟨mask f 3 j,List.mem_filter.mpr ⟨List.mem_range.mpr hd,?_⟩,rfl⟩⟩
  have o := ph.opposite j
  have alt : mask f 0 j = 10 ∨ mask f 0 j = 21 := (ph.first j).2
  have alt' : mask g 0 j = 10 ∨ mask g 0 j = 21 := (ph.second j).2
  rcases alt with a | a <;> rcases alt' with b | b
  · exact (o (a.trans b.symm)).elim
  · rw [a] at y; rw [b] at z
    exact Bool.and_eq_true_iff.mpr ⟨y,z⟩
  · rw [a] at y; rw [b] at z
    exact Bool.and_eq_true_iff.mpr ⟨z,y⟩
  · exact (o (a.trans b.symm)).elim

theorem forced_top (ph : Phases f g) (ok : Law f) (ok' : Law g)
    (sat : Tight f) (sat' : Tight g) (bin : Binary f) (pos : 0 < L) (px : PX f L) :
    Seen f 0 topTwo := by
  have h : Seen (duplicate f) 0 both := Seen.twice
    (fun j => both_mem ph ok ok' sat sat' j) (fun i j => bin _ _) pos (fun i j => px _ _)
  rw [common_rows] at h
  intro j
  have m : Tile.mk (mask f 2 j) (mask f 3 j) (mask f 2 j) (mask f 3 j) =
      ⟨31,0,31,0⟩ := List.mem_singleton.mp (h j)
  have c := congrArg Tile.a m
  have d := congrArg Tile.b m
  change mask f 2 j = 31 at c
  change mask f 3 j = 0 at d
  have e : mask f 0 j = mask f 1 j := (ph.first j).1
  have alt : mask f 0 j = 10 ∨ mask f 0 j = 21 := (ph.first j).2
  change Tile.mk (mask f 0 j) (mask f 1 j) (mask f 2 j) (mask f 3 j) ∈ topTwo
  rw [← e, c, d]
  rcases alt with a | a <;> simp [a,topTwo]

theorem forced_stripe (ph : Phases f g) (ok : Law f) (ok' : Law g)
    (sat : Tight f) (sat' : Tight g) (bin : Binary f) (pos : 0 < L) (px : PX f L) :
    ∀ j, Stripe (window f 3 j) := by
  have h := forced_top ph ok ok' sat sat' bin pos px
  have next : Seen f 3 (down (down (down topTwo))) :=
    ((h.down bin pos px ok sat).down bin pos px ok sat).down bin pos px ok sat
  intro j
  exact of_decide_eq_true (List.all_eq_true.mp checked_three _ (next j))

theorem horizontal_even (ph : Phases f g) (ok : Law f) (ok' : Law g)
    (sat : Tight f) (sat' : Tight g) (bin : Binary f) (pos : 0 < L) (px : PX f L)
    {m : Nat} (per : ∀ j, f 5 (j+m) = f 5 j) : m%2 = 0 := by
  have stripe := forced_stripe ph ok ok' sat sat' bin pos px
  have alt (j : Nat) : mask f 5 j = 10 ∨ mask f 5 j = 21 := (stripe j).2.2.2
  have adj (j : Nat) : mask f 5 j / 2 = mask f 5 (j+1) % 16 := (mask_info bin _ _).2.1
  have q (j : Nat) : mask f 5 j = mask f 5 0 ↔ j%2 = 0 := by
    induction j with
    | zero => simp
    | succ j ih => have := adj j; have := alt 0; have := alt j; have := alt (j+1); omega
  apply (q m).mp
  have p (j : Nat) : f 5 (m+j) = f 5 j := by rw [Nat.add_comm,per]
  have e : f 5 m = f 5 0 := by simpa using per 0
  unfold mask
  rw [p, p, p, p, e]

end GuardStrips.Rigid