import GuardStrips.LayerModel

/-! # Rational schedules and deletion capacities

Use a common positive denominator k. The list of sheets may have
repetitions. The budget is attached to phases, not representatives.
A pooled schedule only has to respect the total deletion cost. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

def Stable (xs : List Point) (P : Point → Prop) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, Fold.phase a = Fold.phase b → P a → P b

structure Schedule (E H : List Point) (k : Nat) (bs : List Sheet) : Prop where
  pos : 0 < k
  fits : ∀ b ∈ bs, Uses E H b
  safe : ∀ b ∈ bs, Sound b
  demand : ∀ P, Stable E P → k * count E P ≤ count (bs.flatMap Sheet.add) P

structure Allocation (E H : List Point) (k : Nat) (bs : List Sheet) : Prop
    extends Schedule E H k bs where
  budget : ∀ Q, Stable H Q → count (bs.flatMap Sheet.del) Q ≤ k * count H Q

variable {E H : List Point} {k : Nat} {bs : List Sheet} {P Q : Point → Prop}

theorem whole (xs : List Point) : Stable xs (fun _ => True) :=
  fun _ _ _ _ _ _ => trivial

theorem cat (xs ys : List Point) (P : Point → Prop) :
    count (xs ++ ys) P = count xs P + count ys P := by
  simp only [count,select,List.filter_append,List.length_append]

theorem reorder (h : E.Perm H) (P : Point → Prop) : count E P = count H P := by
  unfold count select
  exact (h.filter _).length_eq

theorem Schedule.of_perm (input : (bs.flatMap Sheet.add).Perm E)
    (fit : ∀ b ∈ bs, Uses E H b) (safe : ∀ b ∈ bs, Sound b) : Schedule E H 1 bs := by
  refine ⟨by decide,fit,safe,?_⟩
  intro P _
  rw [Nat.one_mul,reorder input]
  exact Nat.le_refl _

theorem Split.alloc (h : Split E H bs) : Allocation E H 1 bs := by
  have fit : ∀ b ∈ bs, Uses E H b := by
    intro b m
    exact ⟨fun _ v => h.inputs.mem_iff.mp (List.mem_flatMap.mpr ⟨b,m,v⟩),
      fun _ v => h.outputs.mem_iff.mp (List.mem_flatMap.mpr ⟨b,m,v⟩)⟩
  refine ⟨Schedule.of_perm h.inputs fit h.safe,?_⟩
  intro Q _
  rw [Nat.one_mul,reorder h.outputs]
  exact Nat.le_refl _

theorem Schedule.inputs (h : Schedule E H k bs) :
    k * E.length ≤ (bs.flatMap Sheet.add).length := by
  simpa only [count_true] using h.demand _ (whole E)

theorem Allocation.outputs (h : Allocation E H k bs) :
    (bs.flatMap Sheet.del).length ≤ k * H.length := by
  simpa only [count_true] using h.budget _ (whole H)

theorem combine (bs : List Sheet)
    (price : ∀ b ∈ bs, count b.add P ≤ count b.del Q) :
    count (bs.flatMap Sheet.add) P ≤ count (bs.flatMap Sheet.del) Q := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,cat,cat]
    exact Nat.add_le_add (price b (by simp)) (ih (fun a m => price a (List.mem_cons_of_mem _ m)))

theorem Schedule.toll (h : Schedule E H k bs) (sp : Stable E P)
    (price : ∀ b, Uses E H b → Sound b → count b.add P ≤ count b.del Q) :
    k * count E P ≤ count (bs.flatMap Sheet.del) Q :=
  Nat.le_trans (h.demand _ sp) (combine bs (fun b m => price b (h.fits b m) (h.safe b m)))

theorem Allocation.bound (h : Allocation E H k bs) (sp : Stable E P) (sq : Stable H Q)
    (price : ∀ b, Uses E H b → Sound b → count b.add P ≤ count b.del Q) :
    count E P ≤ count H Q :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (h.toSchedule.toll sp price) (h.budget _ sq)) h.pos

end GuardStrips.SquareHall.Layer
