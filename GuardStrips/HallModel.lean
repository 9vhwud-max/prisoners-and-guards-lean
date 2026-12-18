import Std

/-! # Finite Hall model

Both shores are enumerated by duplicate-free lists. A predicate need only
describe a subset on the listed sites. The relation is arbitrary, and no
decidability or inhabitation assumptions are built into the matching. -/

namespace GuardStrips.Hall

universe u v
variable {α : Type u} {β : Type v}

open Classical in
noncomputable def select (xs : List α) (p : α → Prop) : List α :=
  xs.filter (fun x => decide (p x))

noncomputable def count (xs : List α) (p : α → Prop) : Nat := (select xs p).length

def near (xs : List α) (R : α → β → Prop) (p : α → Prop) (y : β) : Prop :=
  ∃ x, x ∈ xs ∧ p x ∧ R x y

def Condition (xs : List α) (ys : List β) (R : α → β → Prop) (d : Nat) : Prop :=
  ∀ p : α → Prop, count xs p ≤ count ys (near xs R p) + d

structure Matching (xs : List α) (ys : List β) (R : α → β → Prop) (d : Nat) where
  pick : α → Option β
  valid : ∀ x ∈ xs, ∀ y, pick x = some y → y ∈ ys ∧ R x y
  inj : ∀ x ∈ xs, ∀ z ∈ xs, ∀ y, pick x = some y → pick z = some y → x = z
  loss : count xs (fun x => pick x = none) ≤ d

variable {xs : List α} {ys : List β} {R : α → β → Prop} {d : Nat} {p q : α → Prop}

@[simp] theorem mem_select {x : α} : x ∈ select xs p ↔ x ∈ xs ∧ p x := by
  simp [select]

theorem select_nodup (hx : xs.Nodup) (p : α → Prop) : (select xs p).Nodup :=
  hx.filter _

@[simp] theorem count_nil (p : α → Prop) : count [] p = 0 := rfl

theorem count_cons (x : α) (l : List α) (p : α → Prop) [Decidable (p x)] :
    count (x::l) p = (if p x then 1 else 0) + count l p := by
  by_cases h : p x <;> simp [count,select,h,Nat.add_comm]

@[simp] theorem count_true (xs : List α) : count xs (fun _ => True) = xs.length := by
  simp [count,select]

@[simp] theorem count_false (xs : List α) : count xs (fun _ => False) = 0 := by
  simp [count,select]

theorem count_le (xs : List α) (p : α → Prop) : count xs p ≤ xs.length :=
  List.length_filter_le _ _

theorem count_mono (h : ∀ x ∈ xs, p x → q x) : count xs p ≤ count xs q := by
  classical
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have e := ih (fun y hy => h y (by simp [hy]))
    have a := h x (by simp)
    rw [count_cons,count_cons]
    by_cases b : p x
    · simp [b,a b,e]
    · simp only [b,ite_false,Nat.zero_add]; omega

theorem count_congr (h : ∀ x ∈ xs, p x ↔ q x) : count xs p = count xs q :=
  Nat.le_antisymm (count_mono (fun x hx => (h x hx).mp)) (count_mono (fun x hx => (h x hx).mpr))

theorem count_select (xs : List α) (p q : α → Prop) :
    count (select xs p) q = count xs (fun x => p x ∧ q x) := by
  classical
  unfold count select
  rw [List.filter_filter]
  simp [Bool.and_comm]

theorem count_split (xs : List α) (p q : α → Prop) :
    count (select xs p) q + count (select xs (fun x => ¬p x)) q = count xs q := by
  classical
  rw [count_select,count_select]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons,count_cons,count_cons]
    by_cases a : p x <;> by_cases b : q x <;> simp [a,b] <;> omega

theorem count_complement (xs : List α) (p : α → Prop) :
    count xs p + count xs (fun x => ¬p x) = xs.length := by
  have e := count_split xs p (fun _ => True)
  rw [count_true,count_true,count_true] at e
  exact e

theorem count_pos : 0 < count xs p ↔ ∃ x ∈ xs, p x := by
  rw [count,List.length_pos_iff_exists_mem]
  simp

end GuardStrips.Hall
