import GuardStrips.LayerChain
import GuardStrips.LayerPrice

/-! # Dual certificates valid at every denominator

The first separator uses only three deletion phases. The second gives
the sharp total charge, even if those phase capacities are removed. -/
namespace GuardStrips.SquareHall.Layer.Chain
open Rings Hall
set_option maxHeartbeats 1600000

variable {k : Nat} {bs : List Sheet}

private theorem stablePins : Stable H (fun p => p ∈ pins) := by
  intro a ma b mb e
  have eq := phase_injective (xs:=H) (by decide) ma mb e
  rw [eq]
  exact id

theorem stableA (P : Point → Prop) : Stable A P := by
  intro a ma b mb e
  have eq := phase_injective (xs:=A) (by decide) ma mb e
  rw [eq]
  exact id

theorem insufficient (h : Schedule A H k bs) :
    k * count H (fun p => p ∈ pins) + k ≤ count (bs.flatMap Sheet.del) (fun p => p ∈ pins) := by
  have v := h.toll (Q:=fun p => p ∈ pins) (whole A) (by
    intro b u q
    rw [count_true]
    exact bound b u q)
  rw [count_true,sizes.1] at v
  rw [sizes.2]
  omega

theorem no_allocation (k : Nat) (bs : List Sheet) : ¬ Allocation A H k bs := by
  intro h
  have := insufficient h.toSchedule
  have := h.budget _ stablePins
  have := h.pos
  omega

theorem no_split (bs : List Sheet) : ¬ Split A H bs :=
  fun h => no_allocation 1 bs h.alloc

/-- Add a two-part price over a rational schedule. -/
theorem expenses {D : List Point} (P : Point → Prop) (h : Schedule A D k bs)
    (each : ∀ b, Uses A D b → Sound b →
      b.add.length + count b.add P + b.add.length ≤ b.del.length) :
    k * A.length + k * count A P + k * A.length ≤ (bs.flatMap Sheet.del).length := by
  have all (fs : List Sheet) (ok : ∀ b ∈ fs, Uses A D b ∧ Sound b) :
      (fs.flatMap Sheet.add).length + count (fs.flatMap Sheet.add) P +
        (fs.flatMap Sheet.add).length ≤ (fs.flatMap Sheet.del).length := by
    induction fs with
    | nil => exact Nat.le_refl _
    | cons b fs ih =>
      have v := ok b (by simp)
      have := each b v.1 v.2
      have := ih (fun a m => ok a (List.mem_cons_of_mem _ m))
      simp only [List.flatMap_cons,List.length_append,cat]
      omega
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h.inputs (h.demand _ (stableA P))) h.inputs)
    (all bs (fun u m => ⟨h.fits u m,h.safe u m⟩))

theorem lower (h : Schedule A H k bs) : 10*k ≤ (bs.flatMap Sheet.del).length := by
  have two : count A (fun p => p ∈ middle) = 2 := by
    unfold A
    simp only [count_cons,count_nil]
    decide
  have v := expenses _ h pooled
  rw [two,sizes.1] at v
  omega

theorem no_pool (h : Schedule A H k bs) : k * H.length < (bs.flatMap Sheet.del).length := by
  have := lower h
  have := h.pos
  rw [show H.length = 9 from rfl]
  omega

theorem exact_ten :
    (∀ k bs, Schedule A H k bs → 10*k ≤ (bs.flatMap Sheet.del).length) ∧
    (∃ bs, Schedule A H 1 bs ∧ (bs.flatMap Sheet.del).length = 10) := by
  obtain ⟨fs,p,v,t⟩ := attain
  exact ⟨fun _ _ h => lower h,fs,Schedule.of_perm p
    (fun b m => (v b m).1) (fun b m => (v b m).2),t⟩

end GuardStrips.SquareHall.Layer.Chain
