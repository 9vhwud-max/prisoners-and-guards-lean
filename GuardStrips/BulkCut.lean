import GuardStrips.BulkMatching
import GuardStrips.DiagonalSize
import GuardStrips.HallDefect

/-! Thin diagonal localization. At a cut of depth difference r, only
eight more offsets can leak population. The projection of the cylinder
matching works on the whole exterior at once. -/
namespace GuardStrips.SquareHall
open Hall Rings Arms
variable {n r : Nat} {f : Field}

def Belt (n w : Nat) (g : Field) : Prop :=
  ∀ q ∈ cells n, w < gap n q → g q.1 q.2 = reference n q.1 q.2

def inner (n r : Nat) (q : Point) := gap n q ≤ r

noncomputable def cut (n : Nat) (f : Field) (r : Nat) :=
  splice n (reference n) f (inner n r)

noncomputable def shell (n : Nat) (f : Field) (r : Nat) :=
  count (plus n f) fun e => r < gap n e ∧ gap n e ≤ r+8

theorem cut_legal (hn : 20 ≤ n) (ok : legal n f) (r : Nat) :
    legal n (cut n f r) :=
  splice_legal (BandRepair.repaired_legal n hn) ok _

theorem cut_belt (n : Nat) (f : Field) (r : Nat) : Belt n (r+4) (cut n f r) := by
  rintro ⟨x,y⟩ _ high
  unfold cut splice
  split
  · rename_i h
    have : gap n (x,y) ≤ r := h.2
    omega
  split
  · rename_i h
    obtain ⟨q,_,h,edge⟩ := h.2
    have adj : close q (x,y) := edge
    have := gap_step (n:=n) adj
    unfold inner at h
    omega
  rfl

theorem cut_score (hn : 20 ≤ n) (ok : legal n f) (r : Nat) :
    total n (cut n f r) + count (minus n f) (near (plus n f) close (inner n r)) =
      total n (reference n) + count (plus n f) (inner n r) :=
  splice_count (BandRepair.repaired_legal n hn) ok _

private theorem split_shell (xs : List Point) (n r : Nat) :
    count xs (inner n r) + count xs (fun q => r < gap n q ∧ gap n q ≤ r+8) =
      count xs (inner n (r+8)) := by
  classical
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [count_cons,count_cons,count_cons]
    unfold inner at *
    split <;> split <;> split <;> omega

/-- The charge is one-sided: no need to count missing template sites. -/
theorem cut_bound (hn : 20 ≤ n) (ok : legal n f) (hr : 17 ≤ r) :
    total n f ≤ total n (cut n f r) + shell n f r := by
  obtain ⟨J,b⟩ := bulk_exists hn ok
  let touched := near (plus n f) close (inner n r)
  have far : count (plus n f) (fun e => ¬inner n (r+8) e) ≤
      count (minus n f) (fun h => ¬touched h) := by
    apply inject_count (extras_nodup n f _) J
    · intro e mem d
      unfold inner at d
      obtain ⟨m,c⟩ := b.valid e mem (by omega)
      refine ⟨m,?_⟩
      rintro ⟨z,_,k,a⟩
      have := gap_step (n:=n) c
      have := gap_step (n:=n) a
      unfold inner at k
      omega
    · intro e h d w hw z
      unfold inner at d z
      exact b.inj e h (by omega) w hw (by omega)
  have core := count_complement (minus n f) touched
  have out := count_complement (plus n f) (inner n (r+8))
  have step := split_shell (plus n f) n r
  have score := cut_score hn ok r
  have base : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance ok (BandRepair.repaired_legal n hn)
  unfold shell
  unfold touched at far core
  omega

/-- One of m consecutive cuts pays at most the mean population of
the m disjoint shells. The bound only uses disagreement inside those shells. -/
theorem squeeze_cut (hn : 20 ≤ n) (ok : legal n f) (r m : Nat)
    (hr : 17 ≤ r) (hm : 0 < m) :
    ∃ i, i < m ∧
      m * (total n f - total n (cut n f (r+8*i))) + count (plus n f) (inner n r) ≤
        count (plus n f) (inner n (r+8*m)) := by
  let D := fun i => total n f - total n (cut n f (r+8*i))
  let w := fun i => count (plus n f) (inner n (r+8*i))
  have step (i : Nat) : D i + w i ≤ w (i+1) := by
    have t := cut_bound hn ok (show 17 ≤ r+8*i by omega)
    have a := split_shell (plus n f) n (r+8*i)
    unfold shell at t
    unfold D w
    rw [show r+8*(i+1)=r+8*i+8 by omega]
    omega
  have least (k : Nat) (hk : 0 < k) : ∃ i, i < k ∧ k * D i + w 0 ≤ w k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have b := step k
      by_cases z : k = 0
      · subst k
        exact ⟨0,by omega,by omega⟩
      obtain ⟨j,hj,h⟩ := ih (by omega)
      by_cases d : D j ≤ D k
      · exact ⟨j,by omega,by rw [Nat.succ_mul]; omega⟩
      have := Nat.mul_le_mul_left k (show D k ≤ D j by omega)
      exact ⟨k,by omega,by rw [Nat.succ_mul]; omega⟩
  simpa only [D,w,Nat.mul_zero,Nat.add_zero] using least m hm

theorem compress (hn : 20 ≤ n) (ok : legal n f) (m : Nat) (hm : 0 < m) :
    ∃ g, legal n g ∧ Belt n (13+8*m) g ∧
      m*(total n f-total n g) ≤ (plus n f).length := by
  obtain ⟨i,h,t⟩ := squeeze_cut hn ok 17 m (by omega) hm
  refine ⟨_,cut_legal hn ok (17+8*i),?_,?_⟩
  · exact fun q hq d => cut_belt n _ _ q hq (by omega)
  · have := count_le (plus n f) (inner n (17+8*m))
    omega

theorem belt_count {g : Field} {w : Nat} (b : Belt n w g) :
    (plus n g).length + (minus n g).length ≤ (4*w+2)*n := by
  have x := strip_size n w
  have aux (q : Point) (e : q ∈ plus n g ∨ q ∈ minus n g) :
      q ∈ select (cells n) (inner n w) := by
    have h : q ∈ cells n ∧ g q.1 q.2 ≠ reference n q.1 q.2 := by
      rcases e with h|h
      · obtain ⟨hx,hy,a,c⟩ := extras_mem.mp h
        exact ⟨cells_mem.mpr ⟨hx,hy⟩,by omega⟩
      · obtain ⟨hx,hy,a,c⟩ := holes_mem.mp h
        exact ⟨cells_mem.mpr ⟨hx,hy⟩,by omega⟩
    exact mem_select.mpr ⟨h.1,Nat.le_of_not_gt fun t => h.2 (b q h.1 t)⟩
  have d : (plus n g ++ minus n g).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨extras_nodup _ _ _,holes_nodup _ _ _,?_⟩
    intro q p z h eq
    subst z
    have := extras_mem.mp p
    have := holes_mem.mp h
    omega
  have t := d.length_le_of_subset (show plus n g ++ minus n g ⊆ select (cells n) (inner n w)
      from fun q e => aux q (List.mem_append.mp e))
  rw [List.length_append] at t
  exact Nat.le_trans t x

end GuardStrips.SquareHall
