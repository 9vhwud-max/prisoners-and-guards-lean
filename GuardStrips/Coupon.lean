import GuardStrips.CornerCrop
import GuardStrips.PatchModel
import GuardStrips.RegularCorner

/-! A coupon is a legal improvement supported in the regular part
of the four quadrants. The inner and outer margins make copies portable.
The definition puts no bound on the size of the support. -/
namespace GuardStrips.SquareHall
open Rings Hall
variable {n N t w : Nat} {f : Field}

def safe (n : Nat) (p : Point) : Prop :=
  (10 ≤ level n p.1 ∧ 2*level n p.1 + 50 ≤ n) ∧
  (10 ≤ level n p.2 ∧ 2*level n p.2 + 50 ≤ n)

structure Interior (n : Nat) (f : Field) : Prop where
  ok : legal n f
  add : ∀ q ∈ plus n f, regular n q
  support : ∀ q ∈ changeSet n f (reference n), safe n q

def Coupon (n : Nat) (f : Field) : Prop :=
  20 ≤ n ∧ Interior n f ∧ total n (reference n) < total n f

def Stable : Prop := ∀ n f, ¬Coupon n f

theorem safe_of_near {p q : Point} (h : regular n p) (a : close p q) : safe n q := by
  unfold regular level at h
  unfold safe level
  unfold close at a
  constructor <;> omega

theorem crop_interior (hn : 20 ≤ n) (ok : legal n f) :
    Interior n (splice n (reference n) f (regular n)) := by
  have plus_add (q : Point) (h : q ∈ plus n (splice n (reference n) f (regular n))) :
      regular n q := by
    obtain ⟨x,y,a,b⟩ := extras_mem.mp h
    unfold splice at a
    split at a
    · exact (by assumption : (q.1,q.2) ∈ holes n (reference n) f ∧ regular n (q.1,q.2)).2
    split at a <;> omega
  refine ⟨splice_legal (BandRepair.repaired_legal n hn) ok _,plus_add,?_⟩
  intro q h
  rcases List.mem_append.mp h with a|a
  · exact safe_of_near (plus_add _ a) (by unfold close; omega)
  obtain ⟨x,y,b,c⟩ := holes_mem.mp a
  unfold splice at c
  split at c
  · omega
  split at c
  · rename_i k
    obtain ⟨p,_,r,edge⟩ := k.2
    exact safe_of_near r edge
  omega

theorem crop_loss (hn : 20 ≤ n) (ok : legal n f) (b : Belt n w f) :
    total n f ≤ total n (splice n (reference n) f (regular n)) + (624*w+312) := by
  have e := crop_size n w
  have bad : count (plus n f) (fun q => ¬regular n q) ≤ 624*w+312 := by
    refine Nat.le_trans ?_ e
    apply inject_count (extras_nodup _ _ _) id
    · intro q h d
      obtain ⟨x,y,a,c⟩ := extras_mem.mp h
      have m : q ∈ cells n := cells_mem.mpr ⟨x,y⟩
      refine ⟨m,?_,d⟩
      change gap n q ≤ w
      exact Nat.le_of_not_gt fun t => by have := b q m t; omega
    · exact fun _ _ _ _ _ _ h => h
  have s : total n (splice n (reference n) f (regular n)) +
      count (minus n f) (near (plus n f) close (regular n)) =
      total n (reference n) + count (plus n f) (regular n) :=
    splice_count (BandRepair.repaired_legal n hn) ok _
  have base : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance ok (BandRepair.repaired_legal n hn)
  have := count_le (minus n f) (near (plus n f) close (regular n))
  have := count_complement (plus n f) (regular n)
  omega

theorem stable_belt (h : Stable) (hn : 20 ≤ n) (ok : legal n f) (b : Belt n w f) :
    total n f ≤ total n (reference n) + 624*w+312 := by
  have l := crop_loss hn ok b
  have e := h n (splice n (reference n) f (regular n))
  have u := crop_interior hn ok
  have base : total n (splice n (reference n) f (regular n)) ≤ total n (reference n) :=
    Nat.le_of_not_gt (fun a => e ⟨hn,u,a⟩)
  rw [Nat.add_assoc]
  exact Nat.le_trans l (Nat.add_le_add_right base _)

theorem shove_inj (big : n+20*t ≤ N) (x y : Nat) :
    shove n N t x = shove n N t y → x=y := by
  unfold shove
  split <;> split <;> omega

theorem scatter_inj (big : n+20*t ≤ N) (p q : Point) :
    scatter n N t p = scatter n N t q → p=q := by
  intro e
  exact Prod.ext (shove_inj big _ _ (congrArg Prod.fst e))
    (shove_inj big _ _ (congrArg Prod.snd e))

theorem scatter_inside (big : n+20*t ≤ N) {p : Point} (m : p ∈ cells n) :
    scatter n N t p ∈ cells N := by
  obtain ⟨a,b⟩ := cells_mem.mp m
  rw [cells_mem]
  simp only [scatter,shove]
  constructor <;> split <;> omega

theorem scatter_level (big : n+20*t ≤ N) {x : Nat} (a : x < n) :
    level N (shove n N t x) = level n x + 10*t := by
  unfold level shove
  split <;> omega

theorem change_mem {g : Field} {q : Point} (m : q ∈ changeSet n f g) : q ∈ cells n := by
  rcases List.mem_append.mp m with a|a
  · have t := extras_mem.mp a
    exact cells_mem.mpr ⟨t.1,t.2.1⟩
  · have t := holes_mem.mp a
    exact cells_mem.mpr ⟨t.1,t.2.1⟩

end GuardStrips.SquareHall
