import GuardStrips.CircuitTwinLift
import GuardStrips.CircuitCostFill

/-! # A diameter-two family of free sites has at most five members

Every three-by-three box has at least four occupied template sites.
This is a statement about the *reference*, not the completion. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Rings Hall
set_option maxHeartbeats 1600000

private def vacant (s : Field) :=
  (cells 3).filter fun p => decide (s (6+p.1) (6+p.2) = 0)

private def census (_ : Bool) (s : Field) : Bool := decide ((vacant s).length ≤ 5)

private theorem check :
    ∀ i : Fin 10, ∀ j : Fin 19,
      census true (Twin.sample (10+i.val,10+i.val+j.val)) = true ∧
      (j.val ≤ 4 → census true (Twin.sample (10+i.val+j.val,10+i.val)) = true) ∧
      (4 ≤ j.val → census false (Twin.sample (10+i.val+j.val,10+i.val)) = true) := by
  native_decide

private theorem bottom (xs : List Point) (r : Point → Nat) (pos : 0 < xs.length) :
    ∃ p ∈ xs, ∀ q ∈ xs, r p ≤ r q := by
  induction xs with
  | nil => simp at pos
  | cons p ps ih =>
    by_cases b : 0 < ps.length
    · obtain ⟨y,m,u⟩ := ih b
      rcases Nat.le_total (r p) (r y) with t|t
      · exact ⟨p,.head _,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun x h => Nat.le_trans t (u x h)⟩⟩
      · exact ⟨y,.tail _ m,List.forall_mem_cons.mpr ⟨t,u⟩⟩
    have h : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ps
    exact ⟨p,by simp,by simp⟩

theorem five_blanks {n : Nat} {g : Field} {xs : List Point} (nd : xs.Nodup)
    (blank : ∀ p ∈ xs, Blank n g p) (small : ∀ p ∈ xs, ∀ q ∈ xs, close p q) :
    xs.length ≤ 5 := by
  by_cases b : 0 < xs.length
  · obtain ⟨x,mx,a⟩ := bottom xs Prod.fst b
    obtain ⟨y,my,d⟩ := bottom xs Prod.snd b
    let w := (x.1,y.2)
    have hx := (blank _ mx).place
    have hy := (blank _ my).place
    unfold NW at hx hy
    have law : (vacant (Twin.sample w)).length ≤ 5 := by
      by_cases u : x.1 ≤ y.2+4
      · exact of_decide_eq_true (Twin.lift census check true w hx.1.1 hy.2.1 u)
      exact of_decide_eq_true (Twin.lift census check false w hx.1.1 hy.2.1
        (show y.2+4 ≤ x.1 by omega))
    let put := fun p : Point => (x.1+p.1,y.2+p.2)
    have sub : xs ⊆ (vacant (Twin.sample w)).map put := by
      intro p m
      have l := a _ m
      have r := d _ m
      have i := small p m x mx
      have j := small p m y my
      unfold close at i j
      have t := blank p m
      have nw := t.place
      unfold NW at nw
      have h : template p.1 p.2 = 0 := by
        rw [← nw_reference (n:=n) (by omega) (by omega)]
        exact t.old
      refine List.mem_map.mpr ⟨(p.1-x.1,p.2-y.2),List.mem_filter.mpr
        ⟨cells_mem.mpr (by simp only;omega),decide_eq_true ?_⟩,?_⟩
      · simp only [Twin.sample,w]
        rw [ite_eq_left (by omega),show x.1+(6+(p.1-x.1))-6=p.1 by omega,
          show y.2+(6+(p.2-y.2))-6=p.2 by omega,h]
      · simp only [put,Prod.ext_iff];omega
    have := nd.length_le_of_subset sub
    rw [List.length_map] at this
    omega
  omega

end GuardStrips.SquareHall.RigidCut.Cost
