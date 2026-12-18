import GuardStrips.HearthProfile

/-! Read the entire central strip once, and compare its population with
the difference of the addition and removal counts in the readout. -/
namespace GuardStrips.Hearth
open Rings SquareHall SquareHall.Normal Hall

open SquareHall.Wing (delta delta_eq)
set_option maxHeartbeats 900000

def scan : Nat → List Point
  | 0 => []
  | k+1 => scan k ++ (List.range 10).map (loc k)

theorem scan_mem {p k} :
    p ∈ scan k ↔ ∃ t < k, ∃ i < 10, loc t i = p := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,List.mem_append,ih]
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro (⟨t,ht,i,h,e⟩|⟨i,h,e⟩)
      · exact ⟨t,by omega,i,h,e⟩
      · exact ⟨k,by omega,i,h,e⟩
    · rintro ⟨t,ht,i,h,e⟩
      by_cases a : t=k
      · subst t; exact .inr ⟨i,h,e⟩
      · exact .inl ⟨t,by omega,i,h,e⟩

theorem scan_nd (k : Nat) : (scan k).Nodup := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro i j h e
      apply h
      simp [loc] at e <;> omega
    intro p hp q hq e
    obtain ⟨t,ht,i,_,rfl⟩ := scan_mem.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    simp [loc] at e <;> omega

def both (n : Nat) := scan (10*laps n)

theorem both_nd (n : Nat) : (both n).Nodup := scan_nd _

theorem both_mem {n p} (h : p ∈ both n) :
    p ∈ cells (side n) ∧ -4 ≤ (p.1 : Int) - p.2 ∧ (p.1 : Int) - p.2 ≤ 5 := by
  obtain ⟨t,ht,i,hi,rfl⟩ := scan_mem.mp h
  exact ⟨loc_mem n t i (by omega) hi,by simp [loc] <;> omega⟩

theorem in_both {n p} (h : p ∈ cells n) (b : mid n p) : pack n p ∈ both n := by
  obtain ⟨u,v,x,y⟩ := pack_region h
  unfold mid at b
  rw [delta_eq h] at b
  apply scan_mem.mpr
  exact ⟨(pack n p).2-20, by omega, (pack n p).1+4-(pack n p).2, by omega,
    by apply Prod.ext <;> simp [loc] <;> omega⟩

def onSite (f : Field) (p : Point) := get f p = 1

theorem add_count (xs ys : List Point) (p : Point → Prop) :
    count (xs++ys) p = count xs p + count ys p := by
  simp only [count,select,List.filter_append,List.length_append]

theorem count_eq (f : Field) (m : Nat) :
    count (scan m) (onSite f) = cost (sample f) 0 m := by
  induction m with
  | zero => simp [scan,cost]
  | succ k ih =>
    rw [scan,add_count,ih,cost,Nat.zero_add]
    apply congrArg (fun j => cost (sample f) 0 k + j)
    unfold pop
    suffices e : ∀ l : List Nat, (∀ i ∈ l, i < 10) →
        count (l.map (loc k)) (onSite f) = l.countP (sample f k).val.testBit from
      e _ (fun _ h => List.mem_range.mp h)
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro h
      have a : i<10 := h i (by simp)
      have s := ih (by intro j m;exact h j (by simp [m]))
      classical
      rw [List.map_cons,count_cons,List.countP_cons,s,sample_bit _ _ _ a]
      by_cases h : get f (loc k i) = 1 <;> simp [onSite,h,Nat.add_comm]

theorem count_balance (n : Nat) (f : Field) :
    count (both n) (onSite (packed n f)) + count (both n) (fun p => p ∈ minus (side n) (packed n f)) =
    count (both n) (onSite (reference (side n))) + count (both n) (fun p => p ∈ plus (side n) (packed n f)) := by
  generalize eq : both n = l
  have h : ∀ p ∈ l, p ∈ cells (side n) := fun p hp => (both_mem (eq.symm ▸ hp : p∈both n)).1
  clear eq
  induction l with
  | nil => simp
  | cons p l ih =>
    have c := cells_mem.mp (h p (by simp))
    have s := ih (by intro q m;exact h q (by simp [m]))
    classical
    rw [count_cons,count_cons,count_cons,count_cons]
    have a := bit (BandRepair.repaired_legal (side n) (by unfold side;omega)) c.1 c.2
    change reference (side n) p.1 p.2 ≤ 1 at a
    have b : packed n f p.1 p.2 ≤ 1 := by
      unfold packed plant
      split <;> first | omega | split <;> omega
    rcases (show packed n f p.1 p.2 = 0 ∨ packed n f p.1 p.2 = 1 by omega) with e|e <;>
      rcases (show reference (side n) p.1 p.2 = 0 ∨ reference (side n) p.1 p.2 = 1 by omega) with d|d <;>
      simp only [onSite,get,minus,plus,holes_mem,c.1,c.2,true_and,e,d,Nat.zero_ne_one,Nat.one_ne_zero,
        and_false,false_and,ite_true,ite_false] at s ⊢ <;> omega

end GuardStrips.Hearth
