import GuardStrips.LedgeProfile

/-! The two readout strips are disjoint. Every tracked point lies in the
NW safe zone, but not every deleted point has to lie in a strip. -/
namespace GuardStrips.Ledge
open Rings SquareHall SquareHall.Normal Hall
set_option maxHeartbeats 900000

def scan (v : Bool) : Nat → List Point
  | 0 => []
  | k+1 => scan v k ++ (List.range 9).map (loc v k)

theorem scan_mem {p v k} :
    p ∈ scan v k ↔ ∃ t < k, ∃ i < 9, loc v t i = p := by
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

theorem scan_nd (v k) : (scan v k).Nodup := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro i j h e
      apply h
      cases v <;> simp [loc] at e <;> omega
    intro p hp q hq e
    obtain ⟨t,ht,i,_,rfl⟩ := scan_mem.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    cases v <;> simp [loc] at e <;> omega

def both (n : Nat) := scan false (10*laps n) ++ scan true (10*laps n)

theorem both_nd (n : Nat) : (both n).Nodup := by
  rw [both,List.nodup_append]
  refine ⟨scan_nd _ _,scan_nd _ _,?_⟩
  intro p hp q hq e
  obtain ⟨t,_,i,_,rfl⟩ := scan_mem.mp hp
  obtain ⟨u,_,j,_,rfl⟩ := scan_mem.mp hq
  simp [loc] at e;omega

theorem both_mem {n p} (h : p ∈ both n) :
    p ∈ cells (side n) ∧ 2 ≤ (p.1-p.2)+(p.2-p.1) ∧ (p.1-p.2)+(p.2-p.1) ≤ 10 := by
  have aux (v : Bool) (m : p ∈ scan v (10*laps n)) :
      p ∈ cells (side n) ∧ 2 ≤ (p.1-p.2)+(p.2-p.1) ∧ (p.1-p.2)+(p.2-p.1) ≤ 10 := by
    obtain ⟨t,ht,i,hi,rfl⟩ := scan_mem.mp m
    exact ⟨loc_mem n v t i (by omega) hi,by cases v <;> simp [loc] <;> omega⟩
  exact (List.mem_append.mp h).elim (aux false) (aux true)

theorem in_both {n p} (h : p ∈ cells n) (b : mid n p) : pack n p ∈ both n := by
  obtain ⟨u,v,x,y,e⟩ := pack_region h
  unfold mid at b
  rw [both,List.mem_append,scan_mem,scan_mem]
  by_cases a : (pack n p).1 ≤ (pack n p).2
  · right
    exact ⟨(pack n p).1-10,by omega,(pack n p).2-(pack n p).1-2,by omega,
      by apply Prod.ext <;> simp [loc] <;> omega⟩
  left
  exact ⟨(pack n p).2-10,by omega,(pack n p).1-(pack n p).2-2,by omega,
    by apply Prod.ext <;> simp [loc] <;> omega⟩

def onSite (f : Field) (p : Point) := get f p = 1

theorem add_count (xs ys : List Point) (p : Point → Prop) :
    count (xs++ys) p = count xs p + count ys p := by
  simp only [count,select,List.filter_append,List.length_append]

theorem count_eq (v : Bool) (f : Field) (m : Nat) :
    count (scan v m) (onSite f) = cost (sample v f) 0 m := by
  induction m with
  | zero => simp [scan,cost]
  | succ k ih =>
    rw [scan,add_count,ih,cost,Nat.zero_add]
    apply congrArg (fun j => cost (sample v f) 0 k + j)
    unfold pop
    suffices e : ∀ l : List Nat, (∀ i ∈ l, i < 9) →
        count (l.map (loc v k)) (onSite f) = l.countP (sample v f k).val.testBit from
      e _ (fun _ h => List.mem_range.mp h)
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro h
      have a : i<9 := h i (by simp)
      have s := ih (by intro j m;exact h j (by simp [m]))
      classical
      rw [List.map_cons,count_cons,List.countP_cons,s,sample_bit _ _ _ _ a]
      by_cases h : get f (loc v k i) = 1 <;> simp [onSite,h,Nat.add_comm]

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

end GuardStrips.Ledge
