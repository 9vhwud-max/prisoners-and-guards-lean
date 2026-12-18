import GuardStrips.CircuitCostThree
import GuardStrips.CircuitTwinDefs

/-! # Early termination using just the insertion mask

A covering pair need not know the deletion mask. Its two charges
work in every completion that retains the given local insertions. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 1600000

variable {n : Nat} {g : Field} {q : Point}

theorem cover (hn : 20≤n) (e : Edit n g) (m : q ∈ minus n g)
    (X D : List Point) (all : ∀ p ∈ plus n g, close q p → ∃ r ∈ X, pos q r = p)
    (d : D.length ≤ 2) (live : ∀ r ∈ D, pos q r ∈ plus n g) (cov : covers X D = true) :
    ∃ F : Point → Prop, count (plus n g) F ≤ 2 ∧
      legal n (undo n g F (fun y => y=q)) := by
  let R := D.map (pos q)
  have sub : R ⊆ plus n g := by
    intro p mp
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mp
    exact live r mr
  refine ⟨fun p => p ∈ R,?_,shield_legal hn e.ok m sub ?_⟩
  · have c : count (plus n g) (fun p => p ∈ R) ≤ R.length :=
      (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
        (fun _ v => (mem_select.mp v).2)
    rw [show R.length = D.length from List.length_map _] at c
    exact Nat.le_trans c d
  have u := e.support q (List.mem_append.mpr (.inr m))
  unfold NW at u
  simp only [covers,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at cov
  intro p mp no z a b
  unfold sees at a b
  obtain ⟨r,mr,eq⟩ := all p mp (by unfold close;omega)
  have nD : r ∉ D := fun h => no (List.mem_map.mpr ⟨r,h,eq⟩)
  obtain ⟨v,w⟩ := (cov r mr).resolve_left nD
  simp only [pos,Prod.ext_iff] at eq
  constructor
  · intro h
    subst z
    have yes : Front.near1 o r = true := Front.near_eq.mpr (by
      simp only [sees,o];omega)
    simp [yes] at v
  let t : Point := (z.1+6-q.1,z.2+6-q.2)
  have tmem : t ∈ Probe.box o 1 := (Probe.box_iff (by decide)).mpr
    (by simp only [Probe.within,t,o];omega)
  have yes : Front.near1 t r = true := Front.near_eq.mpr
    (by simp only [sees,t];omega)
  obtain ⟨y,k,s⟩ := (w t tmem).resolve_left (by simp [yes])
  have := Front.near_eq.mp s
  exact ⟨pos q y,List.mem_map_of_mem k,by simp only [sees,pos,t] at this ⊢;omega⟩

end GuardStrips.SquareHall.RigidCut.Cost.Twin
