import GuardStrips.ClusterSearch

/-! Local coordinates and the forced-deletion branch of the search.
Translation by 20 on the probe side leaves room for several hops,
even when the real marked addition needs no diagonal translation. -/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Probe
set_option maxHeartbeats 1800000
variable {n k : Nat} {f : Field} {p q z : Point} {A D : List Point}

def real (k : Nat) (p : Point) : Point := (p.1+10*k-20,p.2+10*k-20)
def good (k : Nat) (p : Point) : Prop := 20 ≤ p.1+10*k ∧ 20 ≤ p.2+10*k

def inside (k : Nat) (X T : List Point) : Prop :=
  ∀ p ∈ X, good k p ∧ real k p ∈ T

theorem extend {X T : List Point} (h : inside k X T)
    (g : good k p) (m : real k p ∈ T) : inside k (p::X) T := by
  intro x a
  rcases List.mem_cons.mp a with rfl|b
  · exact ⟨g,m⟩
  · exact h _ b

theorem aligned (g : good k p) (w : (10 ≤ (real k p).1 ∧ 2*(real k p).1+50 ≤ n) ∧ (10 ≤ (real k p).2 ∧ 2*(real k p).2+50 ≤ n)) :
    reference n (real k p).1 (real k p).2 = cell p.1 p.2 := by
  have e : template (real k p).1 (real k p).2 = template p.1 p.2 := by
    rw [← template_period (real k p).1 (real k p).2 2]
    unfold good at g
    rw [show (real k p).1+10*2=p.1+10*k by simp only [real];omega,
      show (real k p).2+10*2=p.2+10*k by simp only [real];omega,template_period]
  rw [nw_reference (by omega) (by omega),cell_eq,e]

theorem near_real (hp : good k p) (hq : good k q) :
    edge q p = true ↔ close (real k p) (real k q) := by
  simp only [edge,decide_eq_true_eq,close,real]
  unfold good at hp hq
  omega

theorem locate (h : good k q) (s : safe q = true) (d : close p (real k q)) :
    ∃ v ∈ Probe.box q 2, good k v ∧ real k v = p := by
  simp only [safe,decide_eq_true_eq] at s
  simp only [close,real] at d
  unfold good at h
  refine ⟨(p.1+20-10*k,p.2+20-10*k),(box_iff s).mpr ?_,?_,?_⟩ <;>
    simp only [within,good,real,Prod.ext_iff] <;> omega

variable (c : Probe.Supported n f)
include c

theorem forced_hole (pos : (A ++ D).all safe = true)
    (ha : inside k A (plus n f)) (hd : inside k D (minus n f))
    (m : z ∈ centres A) (over : bad A D z = true) :
    ∃ q ∈ (Probe.box z 1).filter (fresh D 1), good k q ∧ real k q ∈ minus n f ∧
      real k q ∉ D.map (real k) ∧ ∃ a ∈ A, close (real k a) (real k q) := by
  obtain ⟨v,mv,mb⟩ := List.mem_flatMap.mp m
  obtain ⟨gv,hv⟩ := ha _ mv
  have nv := c.support _ (List.mem_append.mpr (.inl hv))
  have sv := List.all_eq_true.mp pos _ (List.mem_append.mpr (.inl mv))
  simp only [safe,decide_eq_true_eq] at sv
  have d := (box_iff (by omega)).mp mb
  simp only [NW,real] at nv
  unfold within at d
  unfold good at gv
  apply Classical.byContradiction
  intro no
  let g := paint A D
  have small (u : Point) (h : within z u 1) :
      g u.1 u.2 ≤ f (real k u).1 (real k u).2 := by
    have gu : good k u := by unfold within at h; unfold good;omega
    have wu : (10 ≤ (real k u).1 ∧ 2*(real k u).1+50 ≤ n) ∧ (10 ≤ (real k u).2 ∧ 2*(real k u).2+50 ≤ n) := by
      -- The safe template margin needed below is 10, not 12.
      simp only [real]
      unfold within at h
      omega
    unfold g paint
    split
    · rename_i a
      rw [(extras_mem.mp (ha u a).2).2.2.1]; omega
    split
    · omega
    rename_i nu
    rw [← aligned gu wu]
    apply Nat.le_of_not_gt
    intro gt
    have xr : (real k u).1 < n ∧ (real k u).2 < n := by omega
    have b : reference n (real k u).1 (real k u).2 ≤ 1 :=
      bit (BandRepair.repaired_legal n c.large) xr.1 xr.2
    have hu : real k u ∈ minus n f := holes_mem.mpr ⟨xr.1,xr.2,by omega,by omega⟩
    have fr : fresh D 1 u = true := by
      simp only [fresh,decide_eq_true_eq,← aligned gu wu]
      exact ⟨nu,by omega⟩
    apply no
    refine ⟨u,List.mem_filter.mpr ⟨(box_iff (by omega)).mpr h,fr⟩,gu,hu,?_,v,mv,?_⟩
    rotate_left; · simp only [close,real]; unfold within at h; omega
    intro e
    obtain ⟨a,ma,eq⟩ := List.mem_map.mp e
    have ga := (hd a ma).1
    simp only [real,Prod.ext_iff] at eq
    unfold good at gu ga
    exact nu (show u ∈ D from (show a=u by rw [Prod.ext_iff];omega) ▸ ma)
  have pop := small z (by unfold within;omega)
  have bound := c.ok (real k z).1 (real k z).2 (by simp only [real];omega)
    (by simp only [real];omega)
  have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
  have top := Nat.mul_le_mul (cap (real k z).1) (cap (real k z).2)
  have win (i j : Nat) (hi : i≤2) (hj : j≤2) :
      g (z.1+i-1) (z.2+j-1) ≤ window f n (real k z).1 (real k z).2 i j := by
    have t := small (z.1+i-1,z.2+j-1) (by simp only [within];omega)
    simp only [real] at t ⊢
    unfold window pad
    rw [ite_eq_right (by omega),show z.1+10*k-20+i-1=z.1+i-1+10*k-20 by omega,
      show z.2+10*k-20+j-1=z.2+j-1+10*k-20 by omega]
    exact t
  have l : around (fun i j => g (z.1+i-1) (z.2+j-1)) ≤
      around (window f n (real k z).1 (real k z).2) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact win _ _ (by decide) (by decide)
  simp only [bad,decide_eq_true_eq] at over
  unfold g at pop l
  omega

end GuardStrips.SquareHall.RigidCut.Cluster
