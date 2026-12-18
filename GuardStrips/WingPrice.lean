import GuardStrips.WingShift

/-! # Hall inequalities charging only occupied target-stripe sites -/
namespace GuardStrips.SquareHall.Wing
open Rings Normal Hall
variable {n : Nat} {f : Field} {b : Bool} {p : Point}

def pays (b : Bool) (n : Nat) (p q : Point) :=
  close p q ∧ stripe b (pack n q) = 1

private theorem output_le (hn : 20 ≤ n) (ok : legal n f)
    (add : ∀ p ∈ plus n f, usable b n p) :
    count (plus n f) (fun _ => True) ≤
      count (minus n f) (fun q => reference (order n) (carry b n q).1 (carry b n q).2 = 1) := by
  let g := replica b n f
  have hN : 20 ≤ (order n) := by unfold order side; omega
  have off (p : Point) (m : p ∈ plus (order n) g) : 18 ≤ gap (order n) p := by
    obtain ⟨_,_,v,w⟩ := extras_mem.mp m
    unfold g replica plant at v
    split at v
    · rename_i hit
      obtain ⟨q,hq,t⟩ := List.mem_map.mp hit
      have e : q ∈ cells n := change_mem (List.mem_append.mpr (.inl hq))
      have h := carry_far e (add q hq).2.1
      rw [t] at h
      exact h
    split at v <;> omega
  have law : legal (order n) g := replica_legal hn ok add
  have upper := off_center hN law off
  have a : total (order n) g + (minus (order n) g).length = total (order n) (reference (order n)) + (plus (order n) g).length :=
    balance law (BandRepair.repaired_legal (order n) hN)
  have lo : count (plus n f) (fun _ => True) ≤ count (plus (order n) g) (fun _ => True) := by
    apply inject_count (extras_nodup _ _ _) (carry b n)
    · intro p hp _
      have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl hp))
      obtain ⟨x,y⟩ := cells_mem.mp (carry_mem h b)
      obtain ⟨_,_,v,w⟩ := extras_mem.mp hp
      have eq : reference (order n) (carry b n p).1 (carry b n p).2 = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (carry_le h h (add p hp) (by unfold close;omega))
          (Nat.le_of_eq w))
      have e := plant_image ok (BandRepair.repaired_legal n hn) (carry_inj hn b) h (eq.trans w.symm)
      exact ⟨extras_mem.mpr ⟨x,y,e.trans v,eq⟩,trivial⟩
    · exact fun p _ _ q _ _ => carry_inj hn b p q
  let on := fun q => reference (order n) (carry b n q).1 (carry b n q).2 = 1
  have sub : minus (order n) g ⊆ (select (minus n f) on).map (carry b n) := by
    intro p hp
    obtain ⟨_,_,v,w⟩ := holes_mem.mp hp
    unfold g replica plant at w
    split at w
    · omega
    split at w
    · rename_i hit
      obtain ⟨q,hq,t⟩ := List.mem_map.mp hit
      exact List.mem_map.mpr ⟨q,mem_select.mpr ⟨hq,by unfold on; rw [t]; exact v⟩,t⟩
    omega
  have hi := (holes_nodup (order n) g (reference (order n))).length_le_of_subset sub
  rw [List.length_map] at hi
  change (minus (order n) g).length ≤ (select (minus n f) on).length at hi
  rw [count_true] at lo
  rw [count_true] at lo ⊢
  change _ ≤ (select (minus n f) on).length
  omega

theorem usable_cut (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop)
    (sel : ∀ p ∈ plus n f, A p → usable b n p) :
    count (plus n f) A ≤ count (minus n f) (near (plus n f) (pays b n) A) := by
  let g := splice n (reference n) f A
  have old : legal n (reference n) := BandRepair.repaired_legal n hn
  have add (p : Point) (hp : p ∈ plus n g) : usable b n p := by
    obtain ⟨_,_,v,u⟩ := extras_mem.mp hp
    unfold g splice at v
    split at v
    · rename_i hit
      exact sel p hit.1 hit.2
    split at v <;> omega
  have bound := output_le hn (splice_legal old ok A) add
  refine Nat.le_trans ?_ (Nat.le_trans bound ?_)
  · apply inject_count (extras_nodup _ _ _) id
    · intro p h a
      obtain ⟨x,y,v,w⟩ := extras_mem.mp h
      refine ⟨extras_mem.mpr ⟨x,y,?_,w⟩,trivial⟩
      exact ite_eq_left ⟨h,a⟩
    · exact fun _ _ _ _ _ _ e => e
  · apply inject_count (holes_nodup _ _ _) id
    · intro q h on
      obtain ⟨x,y,v,u⟩ := holes_mem.mp h
      unfold splice at u
      split at u
      · omega
      split at u
      · rename_i hit
        obtain ⟨p,hp,a,c⟩ := hit.2
        have m : q ∈ cells n := cells_mem.mpr ⟨x,y⟩
        have e := carry_value m (sel p hp a) c
        exact ⟨hit.1,p,hp,a,c,e.symm.trans on⟩
      omega
    · exact fun _ _ _ _ _ _ e => e

theorem usable_matching (hn : 20 ≤ n) (ok : legal n f) (b : Bool) :
    ∃ J : Point → Point,
      (∀ p ∈ plus n f, usable b n p → J p ∈ minus n f ∧ pays b n p (J p)) ∧
      (∀ p ∈ plus n f, usable b n p → ∀ q ∈ plus n f, usable b n q → J p = J q → p=q) := by
  have h : Condition (select (plus n f) (usable b n)) (minus n f) (pays b n) 0 := by
    intro A
    rw [count_select,Nat.add_zero]
    refine Nat.le_trans (usable_cut hn ok _ (fun _ _ e => e.1)) ?_
    apply count_mono
    rintro q _ ⟨p,h,⟨s,a⟩,c⟩
    exact ⟨p,mem_select.mpr ⟨h,s⟩,a,c⟩
  obtain ⟨J,a,i⟩ := perfect (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) h
  exact ⟨J,fun p h t => a p (mem_select.mpr ⟨h,t⟩),
    fun p h t q g u => i p (mem_select.mpr ⟨h,t⟩) q (mem_select.mpr ⟨g,u⟩)⟩

end GuardStrips.SquareHall.Wing
