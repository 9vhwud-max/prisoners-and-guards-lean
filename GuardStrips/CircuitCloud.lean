import GuardStrips.CircuitCloudColor

/-! # Free-site packings at the first winning deletion budget

A site that ceases to be free after a single insertion lies within
distance two of the inserted site. Thus every separated set may be
inserted simultaneously. The five-colouring of the vacant template
graph converts this packing bound into a count of all free sites.
The statements keep the one-unit budget as an explicit hypothesis. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Rings Hall Frost
set_option maxHeartbeats 1700000

def CloudCap (n : Nat) (f : Field) :=
  ∀ g, Edit n g → (minus n g).length = (minus n f).length →
    total n g ≤ total n (reference n) + 1

def install : List Point → Field → Field
  | [], g => g
  | p::xs, g => install xs (fill g p)

variable {n : Nat} {f g : Field} {p q : Point} {xs : List Point}

theorem Blank.vacant (a : Blank n g p) : Cloud.Vacant p := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := a.place
  refine ⟨i,k,?_⟩
  rw [← nw_reference (n:=n) (by omega) (by omega)]
  exact a.old

theorem Free.gain (a : Free n g p) (e : Edit n g) :
    total n (fill g p) = total n g + 1 := by
  have hn : 20 ≤ n := by have := a.place;unfold NW at this;omega
  have u : total n (fill g p) + (minus n (fill g p)).length =
      total n (reference n) + (plus n (fill g p)).length :=
    balance a.legal (BandRepair.repaired_legal n hn)
  have v : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance e.ok (BandRepair.repaired_legal n hn)
  have := a.sizes
  omega

theorem Free.obstacle (a : Free n g p) (b : Free n g q) (e : Edit n g) (ne : p ≠ q)
    (no : ¬ Free n (fill g q) p) :
    close p q ∧ ∃ z, sees z p ∧ sees z q ∧ full n (fill (fill g q) p) z ∧
      (z=p ∨ Tight n (fill g q) z) := by
  have empty : fill g q p.1 p.2 = 0 := by simp [fill,ne,a.empty]
  obtain ⟨y,m,h,u⟩ := collision a (b.extended e) empty no
  have eq : y=q := by
    obtain ⟨_,_,on,off⟩ := extras_mem.mp m
    apply Classical.byContradiction
    intro out
    rw [fill,Prod.eta,ite_eq_right out] at on
    omega
  subst y
  exact ⟨h,u⟩

theorem Free.persists (a : Free n g p) (b : Free n g q) (e : Edit n g) (far : ¬ close p q) :
    Free n (fill g q) p := by
  have ne : p ≠ q := by intro eq;subst q;exact far (by unfold close;omega)
  exact Classical.byContradiction fun no => far (a.obstacle b e ne no).1

theorem install_all (e : Edit n g) (live : ∀ p ∈ xs, Free n g p)
    (far : xs.Pairwise (fun p q => ¬close p q)) :
    Edit n (install xs g) ∧ (minus n (install xs g)).length = (minus n g).length ∧
      total n (install xs g) = total n g + xs.length := by
  induction xs generalizing g with
  | nil => exact ⟨e,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp far
    have hp := live p List.mem_cons_self
    have rest : ∀ q ∈ xs, Free n (fill g p) q := by
      intro q m
      exact (live q (List.mem_cons_of_mem _ m)).persists hp e (fun h => a q m (close_comm.mp h))
    obtain ⟨u,v,w⟩ := ih (hp.extended e) rest b
    refine ⟨u,v.trans hp.sizes.2,?_⟩
    rw [install,w,hp.gain e,List.length_cons]
    omega

theorem cloud_pack (cap : CloudCap n f) (e : Edit n g)
    (budget : (minus n g).length = (minus n f).length)
    (live : ∀ p ∈ xs, Free n g p) (far : xs.Pairwise (fun p q => ¬close p q)) :
    total n g + xs.length ≤ total n (reference n) + 1 := by
  obtain ⟨u,v,w⟩ := install_all e live far
  rw [← w]
  exact cap _ u (v.trans budget)

private theorem partition (xs : List Point) (live : ∀ p ∈ xs, Free n g p) :
    xs.length = count xs (fun p => Cloud.colour p = 1) + count xs (fun p => Cloud.colour p = 2) +
      count xs (fun p => Cloud.colour p = 3) + count xs (fun p => Cloud.colour p = 4) +
      count xs (fun p => Cloud.colour p = 5) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have v := ih (fun q m => live q (List.mem_cons_of_mem _ m))
    have := Cloud.bounds (live p List.mem_cons_self).vacant
    simp only [count_cons,List.length_cons]
    split <;> split <;> split <;> split <;> split <;> omega

/-- Five times the remaining budget bounds the entire cloud,
not just its maximum separated subset. -/
theorem cloud_count (cap : CloudCap n f) (e : Edit n g)
    (budget : (minus n g).length = (minus n f).length) (nd : xs.Nodup)
    (live : ∀ p ∈ xs, Free n g p) :
    5 * total n g + xs.length ≤ 5 * (total n (reference n) + 1) := by
  have bound (k : Nat) :
      total n g + count xs (fun p => Cloud.colour p = k) ≤ total n (reference n) + 1 := by
    apply cloud_pack cap e budget (fun _ m => live _ (mem_select.mp m).1)
    apply List.Pairwise.imp_of_mem _ (select_nodup nd _)
    intro p q a b ne c
    obtain ⟨mp,u⟩ := mem_select.mp a
    obtain ⟨mq,v⟩ := mem_select.mp b
    exact ne (Cloud.proper (live p mp).vacant (live q mq).vacant c (u.trans v.symm))
  have := partition xs live
  have := bound 1
  have := bound 2
  have := bound 3
  have := bound 4
  have := bound 5
  omega

theorem cloud_total (cap : CloudCap n f) (e : Edit n g)
    (budget : (minus n g).length = (minus n f).length) :
    count (cells n) (Free n g) ≤ 5 * (total n (reference n) + 1 - total n g) := by
  have h := cloud_count cap e budget (select_nodup (cells_nodup n) (Free n g))
    (fun _ m => (mem_select.mp m).2)
  unfold count
  omega

variable (c : Canonical n f) (cap : CloudCap n f)
include c cap

theorem cloud_empty : ¬Free n f p := by
  intro a
  have e : Edit n f := ⟨c.ok,c.support⟩
  have := cap _ (a.extended e) a.sizes.2
  have := a.gain e
  have := c.one
  omega

theorem Tie.pair (t : Tie n g) (budget : (minus n g).length = (minus n f).length)
    (a : Free n g p) (b : Free n g q) (ne : p ≠ q) :
    close p q ∧ ∃ z, sees z p ∧ sees z q ∧ full n (fill (fill g q) p) z ∧
      (z=p ∨ Tight n (fill g q) z) := by
  apply a.obstacle b t.toEdit ne
  have next := b.canonical c t budget
  apply cloud_empty next
  intro w h k
  exact cap w h (k.trans (b.sizes.2.trans budget))

theorem Tie.close_free (t : Tie n g) (budget : (minus n g).length = (minus n f).length)
    (a : Free n g p) (b : Free n g q) : close p q := by
  by_cases ne : p=q
  · subst q
    unfold close;omega
  exact (t.pair c cap budget a b ne).1

/-- Exact occupancy before either insertion. At an inserted centre
four neighbours were already present. At an old centre both insertions
raise a count of three to the illegal count of five. -/
theorem Tie.precise (t : Tie n g) (budget : (minus n g).length = (minus n f).length)
    (a : Free n g p) (b : Free n g q) (ne : p ≠ q) :
    ∃ z, sees z p ∧ sees z q ∧ (((z=p ∨ z=q) ∧ around (window g n z.1 z.2) = 4) ∨
      (g z.1 z.2 = 1 ∧ around (window g n z.1 z.2) = 3)) := by
  obtain ⟨_,z,s,v,h,u⟩ := t.pair c cap budget a b ne
  have capz : capacity n z = 4 := by
    have := a.place
    unfold NW at this
    unfold sees at s
    unfold capacity span
    rw [ite_eq_right (show ¬z.1=0 by omega),ite_eq_left (show z.1+1<n by omega),
      ite_eq_right (show ¬z.2=0 by omega),ite_eq_left (show z.2+1<n by omega)]
  have rimQ := b.raise.rim b.cell v
  have rimP := a.raise.rim a.cell s
  refine ⟨z,s,v,?_⟩
  rcases u with eq|tight
  · have commute : fill (fill g q) p = fill (fill g p) q := by
      funext i j
      simp only [fill]
      split <;> split <;> rfl
    rw [commute] at h
    have lift : Blank n (fill g p) q := ⟨b.place,b.old,by simp [fill,Ne.symm ne,b.empty]⟩
    have no : ¬ full n (fill g p) z := by
      rintro ⟨m,on,too⟩
      obtain ⟨i,j⟩ := cells_mem.mp m
      rcases a.legal _ _ i j with off|⟨_,bound⟩ <;> omega
    have r := (lift.raise.tight lift.cell v no h).resolve_left (fun e => ne (eq.symm.trans e))
    have := r.2.2
    rw [ite_eq_left eq.symm] at rimP
    exact .inl ⟨.inl eq,by omega⟩
  have hi := tight.2.2
  by_cases e : z=q
  · rw [ite_eq_left e.symm] at rimQ
    exact .inl ⟨.inr e,by omega⟩
  rw [ite_eq_right (Ne.symm e)] at rimQ
  have on := tight.2.1
  rw [fill,Prod.eta,ite_eq_right e] at on
  exact .inr ⟨on,by omega⟩

end GuardStrips.SquareHall.RigidCut.Cost
