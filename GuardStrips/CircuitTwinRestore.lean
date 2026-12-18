import GuardStrips.CircuitTwinWindow
import GuardStrips.CircuitTwinLegal
import GuardStrips.CircuitTwinDefs

/-! # Recovering a nearby hole from one certified local test

The chosen clear list may contain blank sites that are not actual
requests. They cost nothing: in the checked window the true reference
agrees with the sample and they are already empty. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2000000

variable {n : Nat} {g : Field} {q : Point}

theorem restore (hn : 20≤n) (e : Edit n g) (m : q ∈ minus n g) {p : Point}
    (l : 4≤p.1 ∧ 4≤p.2 ∧ p.1≤8 ∧ p.2≤8) (h : pos q p ∈ minus n g)
    {D : List Point} (d : D.length ≤ 2)
    (s : ∀ r ∈ D, sample q r.1 r.2 = 0 ∧ 2 ≤ r.1 ∧ 2 ≤ r.2 ∧ r.1 ≤ 10 ∧ r.2 ≤ 10)
    (u : Probe.pass (undoLocal (actual n g q) p D) p = true) :
    ∃ F : Point → Prop, count (plus n g) F ≤ 2 ∧
      legal n (undo n g F (fun y => y=pos q p)) := by
  have a := e.support _ (List.mem_append.mpr (.inr m))
  have b := e.support _ (List.mem_append.mpr (.inr h))
  unfold NW at a
  let F := fun y => y ∈ D.map (pos q)
  have bound : count (plus n g) F ≤ (D.map (pos q)).length :=
    (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
      (fun _ v => (mem_select.mp v).2)
  rw [List.length_map] at bound
  refine ⟨F, Nat.le_trans bound d,?_⟩
  apply above (c:=o) (q:=q) (r:=p) hn e.ok b (by omega) (by simp only [o];omega) u
  intro t ct
  change undo n g F (fun y => y=pos q p) (pos q t).1 (pos q t).2 ≤
    undoLocal (actual n g q) p D t.1 t.2
  simp only [NW,pos] at b
  unfold close at ct
  have mt : pos q t ∈ cells n := cells_mem.mpr (by simp only [pos];omega)
  have ref : sample q t.1 t.2 = reference n (pos q t).1 (pos q t).2 := by
    simp only [sample,pos]
    rw [ite_eq_left (by omega),nw_reference (by omega) (by omega)]
  have bin := bit e.ok (cells_mem.mp mt).1 (cells_mem.mp mt).2
  simp only [undoLocal,Prod.eta]
  split
  · exact undo_bits e.ok _ mt
  rename_i ne
  have diff : pos q t ≠ pos q p := by
    intro eq
    apply ne
    simp only [pos,Prod.ext_iff] at eq ⊢
    omega
  have le : undo n g F (fun y => y=pos q p) (pos q t).1 (pos q t).2 ≤
      g (pos q t).1 (pos q t).2 := by
    simp only [undo,Prod.eta,diff,and_false,ite_false]
    split <;> omega
  split
  · rename_i v
    by_cases on : g (pos q t).1 (pos q t).2 = 1
    · have x : pos q t ∈ plus n g :=
        extras_mem.mpr ⟨(cells_mem.mp mt).1,(cells_mem.mp mt).2,on,ref.symm.trans (s t v).1⟩
      have z : F (pos q t) := List.mem_map_of_mem v
      simp only [undo,Prod.eta,x,z,and_self,ite_true,Nat.le_refl]
    omega
  rw [actual_eq hn e t (by omega) (by simp only [pos];omega)]
  exact le

end GuardStrips.SquareHall.RigidCut.Cost.Twin
