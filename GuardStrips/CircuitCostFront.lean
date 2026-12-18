import GuardStrips.CircuitCostTable
import GuardStrips.RigidCutGeometry

/-! # Transfer a front certificate to an arbitrary ordinary NW edit

A candidate is tested using the margin of the *request*. This matters
near the edge of the NW coordinate range: a radius-four neighbourhood
of the chosen hole need not itself lie in the template region.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost.Front
open Rings Hall
set_option maxHeartbeats 2000000

def pos (q p : Point) : Point := (q.1+p.1-4,q.2+p.2-4)
def idx (q p : Point) : Point := (p.1+4-q.1,p.2+4-q.2)

def First (n : Nat) (g : Field) (q : Point) :=
  q ∈ minus n g ∧ ∀ r ∈ minus n g, ¬before r q

variable {n : Nat} {g : Field} {q p z : Point}

theorem earliest (m : 0 < (minus n g).length) : ∃ q, First n g q := by
  have aux (xs : List Point) (h : 0 < xs.length) :
      ∃ q ∈ xs, ∀ r ∈ xs, ¬before r q := by
    induction xs with
    | nil => simp at h
    | cons a xs ih =>
      by_cases b : 0 < xs.length
      · obtain ⟨y,my,minimal⟩ := ih b
        by_cases e : before a y
        · refine ⟨a,by simp,?_⟩
          intro r u
          rcases List.mem_cons.mp u with rfl|v
          · unfold before; omega
          have := minimal r v
          unfold before at *
          omega
        refine ⟨y,List.mem_cons_of_mem _ my,?_⟩
        intro r u
        rcases List.mem_cons.mp u with rfl|v
        · exact e
        exact minimal r v
      have eq : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      exact ⟨a,by simp,by simp [before]⟩
  exact aux _ m

theorem possible_mem (hn : 20≤n) (e : Edit n g) (m : First n g q)
    (adj : close o p) (a : pos q p ∈ plus n g) : p ∈ possible (sample q) := by
  have hp := e.support _ (List.mem_append.mpr (.inl a))
  have hq := e.support _ (List.mem_append.mpr (.inr m.1))
  have az := (extras_mem.mp a).2.2
  simp only [NW,pos] at hp hq az
  simp only [o,close] at adj
  let v := forced (sample q) p
  have small (t : Point) (c : close p t) : v t.1 t.2 ≤ g (q.1+t.1-4) (q.2+t.2-4) := by
    unfold close at c
    simp only [v,forced,Prod.eta]
    split
    · subst t
      omega
    split
    · rename_i d
      have earlier : before (pos q t) q := by
        simp only [before,o,pos] at d ⊢
        omega
      have w : sample q t.1 t.2 = reference n (q.1+t.1-4) (q.2+t.2-4) := by
        rw [sample,ite_eq_left (by omega),nw_reference (by omega) (by omega)]
      rw [w]
      have b : reference n (q.1+t.1-4) (q.2+t.2-4) ≤ 1 :=
        bit (BandRepair.repaired_legal n hn) (by omega) (by omega)
      apply Nat.le_of_not_gt
      intro bad
      exact m.2 (pos q t) (holes_mem.mpr (by simp only [pos]; omega)) earlier
    exact Nat.zero_le _
  rw [possible,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨(Probe.box_iff (by decide)).mpr (by simp only [Probe.within,o];omega),?_,?_⟩
  · rw [sample,ite_eq_left (by omega),← nw_reference (n:=n) (by omega) (by omega)]
    exact az.2
  rw [Probe.pass,List.all_eq_true]
  intro t mt
  have l := (Probe.box_iff (by omega)).mp mt
  unfold Probe.within at l
  have pop := small t (by unfold close;omega)
  have bound := e.ok (q.1+t.1-4) (q.2+t.2-4) (by omega) (by omega)
  have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
  have top := Nat.mul_le_mul (cap (q.1+t.1-4)) (cap (q.2+t.2-4))
  have sub (i j : Nat) (hi : i≤2) (hj : j≤2) :
      v (t.1+i-1) (t.2+j-1) ≤ window g n (q.1+t.1-4) (q.2+t.2-4) i j := by
    unfold window pad
    rw [ite_eq_right (by omega),show q.1+t.1-4+i-1=q.1+(t.1+i-1)-4 by omega,
      show q.2+t.2-4+j-1=q.2+(t.2+j-1)-4 by omega]
    exact small (t.1+i-1,t.2+j-1) (by simp only [close];omega)
  have around_le : around (fun i j => v (t.1+i-1) (t.2+j-1)) ≤
      around (window g n (q.1+t.1-4) (q.2+t.2-4)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact sub _ _ (by decide) (by decide)
  apply decide_eq_true
  change v t.1 t.2=0 ∨ around (fun i j => v (t.1+i-1) (t.2+j-1)) ≤ 4
  omega

def Shields (n : Nat) (g : Field) (q : Point) (R : List Point) :=
  ∀ a ∈ plus n g, a ∉ R → ∀ z, sees z q → sees z a →
    z ≠ q ∧ ∃ d ∈ R, sees z d

theorem triple (hn : 20≤n) (e : Edit n g) (m : First n g q) :
    ∃ R : List Point, R.length ≤ 3 ∧ R ⊆ plus n g ∧ Shields n g q R := by
  have hq := e.support _ (List.mem_append.mpr (.inr m.1))
  have check := valid q hq.1.1 hq.2.1
  unfold NW at hq
  have one : sample q 4 4 = 1 := by
    simp only [sample,Nat.add_sub_cancel,show (4≤8 ∧ 4≤8) by decide]
    rw [← nw_reference (n:=n) (by omega) (by omega)]
    exact (holes_mem.mp m.1).2.2.1
  simp only [good,one,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    List.all_eq_true,List.any_eq_true] at check
  let X := (possible (sample q)).filter fun p => decide (pos q p ∈ plus n g)
  obtain ⟨D,sub,ok⟩ := check X (part_filter _ _)
  have dsub : D ⊆ X := part_sub sub
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  refine ⟨D.map (pos q),by rw [List.length_map];exact ok.1,?_,?_⟩
  · intro a ma
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp ma
    exact of_decide_eq_true (List.mem_filter.mp (dsub u)).2
  intro a ma no z vz va
  unfold sees at vz va
  have eq : pos q (idx q a)=a := by simp only [pos,idx,Prod.ext_iff]; omega
  have ax : idx q a ∈ X := by
    have v : pos q (idx q a) ∈ plus n g := eq.symm ▸ ma
    exact List.mem_filter.mpr ⟨possible_mem hn e m (by simp only [close,o,idx];omega) v,
      decide_eq_true v⟩
  have notD : idx q a ∉ D := fun u => no (List.mem_map.mpr ⟨_,u,eq⟩)
  obtain ⟨l,r⟩ := (ok.2 (idx q a) ax).resolve_left notD
  constructor
  · intro eqz
    have h : near1 o (idx q a) = true := near_eq.mpr (by
      simp only [sees,o,idx]
      subst z
      omega)
    simp [h] at l
  have iz : idx q z ∈ Probe.box o 1 := (Probe.box_iff (by decide)).mpr (by
    simp only [Probe.within,o,idx];omega)
  have ha : near1 (idx q z) (idx q a) = true := near_eq.mpr (by
    simp only [sees,idx];omega)
  obtain ⟨d,u,s⟩ := (r _ iz).resolve_left (by simp [ha])
  have v := near_eq.mp s
  exact ⟨pos q d,List.mem_map_of_mem u,by simp only [sees,idx,pos] at v ⊢;omega⟩

end GuardStrips.SquareHall.RigidCut.Cost.Front
