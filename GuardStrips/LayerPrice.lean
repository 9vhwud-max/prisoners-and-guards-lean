import GuardStrips.LayerFraction

/-! # Prices on any sheet of an NW edit

The finite board used to encode one sheet need not be legal. We use a
quotient cut on it and charge only the distinct relevant deletion phases.
The final matching is on actual occurrences but uses the translated
relation, not necessarily a local edge on the original board. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

variable {n k : Nat} {f : Field} {bs : List Sheet} {b : Sheet} {p : Point}

private def paint (n : Nat) (b : Sheet) : Field := fun x y =>
  if (x,y) ∈ b.add then 1 else if (x,y) ∈ b.del then 0 else reference n x y

private theorem add_mem (use : Uses (plus n f) (minus n f) b) :
    p ∈ plus n (paint n b) ↔ p ∈ b.add := by
  rw [extras_mem]
  simp only [paint,Prod.eta]
  split
  · rename_i m
    have := extras_mem.mp (use.1 m)
    exact iff_of_true ⟨this.1,this.2.1,rfl,this.2.2.2⟩ m
  rename_i h
  split <;> exact iff_of_false (by omega) h

private theorem del_mem (use : Uses (plus n f) (minus n f) b) :
    p ∈ minus n (paint n b) ↔ p ∈ b.del := by
  rw [holes_mem]
  simp only [paint,Prod.eta]
  split
  · rename_i m
    have := extras_mem.mp (use.1 m)
    refine iff_of_false (by omega) ?_
    intro v
    have := holes_mem.mp (use.2 v)
    omega
  split
  · rename_i m
    have := holes_mem.mp (use.2 m)
    exact iff_of_true ⟨this.1,this.2.1,this.2.2.1,rfl⟩ m
  rename_i h
  exact iff_of_false (by omega) h

private theorem mono {v w : Field} (h : test 8 w) (m : ∀ i j, v i j ≤ w i j) :
    test 8 v := by
  have l : around v ≤ around w := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact m _ _
  have := m 1 1
  unfold test at *
  omega

private theorem agrees (use : Uses (plus n f) (minus n f) b) (ok : Sound b) :
    Fold.Admissible n (paint n b) (fun _ => True) := by
  intro p m _ z v
  apply mono (ok.2 p ((add_mem use).mp m) z v)
  intro i j
  simp only [Fold.pattern,Fold.erases,Fold.inserts,del_mem use,add_mem use,true_and,
    image,List.mem_map]
  split
  · exact Nat.zero_le _
  exact Nat.le_refl _

theorem phase_injective {xs : List Point} (nd : (xs.map Fold.phase).Nodup)
    {a p : Point} (ma : a ∈ xs) (mp : p ∈ xs) (e : Fold.phase a = Fold.phase p) :
    a = p := by
  induction xs with
  | nil => simp at ma
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ma with rfl|u <;> rcases List.mem_cons.mp mp with rfl|v
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨p,v,e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨a,u,e⟩))
    exact ih nd.2 u v

theorem sheet_cut (hn : 20 ≤ n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (P : Point → Prop) (b : Sheet) (use : Uses (plus n f) (minus n f) b) (ok : Sound b) :
    count b.add P ≤ count b.del (near (plus n f) Fold.Linked P) := by
  have sup : ∀ p ∈ changeSet n (paint n b) (reference n), NW n p := by
    intro p m
    apply supp
    rw [changeSet,List.mem_append] at m ⊢
    exact m.imp (fun u => use.1 ((add_mem use).mp u)) (fun u => use.2 ((del_mem use).mp u))
  have uq : Fold.Unique n (paint n b) P := by
    intro a ma _ p mp _ v
    have eq := phase_injective ok.1 ((add_mem use).mp ma) ((add_mem use).mp mp)
      (Fold.phase_iff.mpr (.inr (.inl v)))
    subst a
    obtain ⟨t,h,l,_⟩ := v
    omega
  have s := Fold.local_cut hn sup uq (Fold.thin (agrees use ok) (fun _ _ _ => trivial))
  have d : b.add.Nodup :=
    (List.pairwise_map.mp ok.1).imp (fun ne e => ne (congrArg Fold.phase e))
  have l : count b.add P ≤ count (plus n (paint n b)) P :=
    (select_nodup d _).length_le_of_subset (by simp only [List.subset_def,mem_select,add_mem use];simp)
  apply Nat.le_trans (Nat.le_trans l s)
  have nd := select_nodup (holes_nodup n (paint n b) (reference n)) (Fold.reps n (paint n b))
  apply (select_nodup nd _).length_le_of_subset
  intro y m
  obtain ⟨h,a,u,v,e⟩ := mem_select.mp m
  exact mem_select.mpr ⟨(del_mem use).mp (mem_select.mp h).1,a,use.1 ((add_mem use).mp u),v,e⟩

theorem cost (hn : 20 ≤ n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (b : Sheet) (use : Uses (plus n f) (minus n f) b) (ok : Sound b) :
    b.add.length ≤ b.del.length := by
  have h := Nat.le_trans (sheet_cut hn supp (fun _ => True) b use ok) (count_le _ _)
  rwa [count_true] at h

theorem price (hn : 20 ≤ n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (h : Schedule (plus n f) (minus n f) k bs) :
    k * (plus n f).length ≤ (bs.flatMap Sheet.del).length := by
  have v := h.toll (Q:=fun _ => True) (whole _) (by
    intro b u q
    rw [count_true,count_true]
    exact cost hn supp b u q)
  simpa only [count_true] using v

def closure (E : List Point) (P : Point → Prop) (p : Point) :=
  ∃ q ∈ E, P q ∧ Fold.phase p = Fold.phase q

/-- Fractional schedules with phase budgets give an integral matching
between physical occurrences, using translated distance-two edges. -/
theorem translated_matching (hn : 20 ≤ n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (h : Allocation (plus n f) (minus n f) k bs) :
    Nonempty (Matching (plus n f) (minus n f) Fold.Linked 0) := by
  apply hall (extras_nodup _ _ _) (holes_nodup _ _ _)
  intro P
  rw [Nat.add_zero]
  let R := closure (plus n f) P
  have sp : Stable (plus n f) R := by
    rintro a _ b _ e ⟨q,m,u,v⟩
    exact ⟨q,m,u,e.symm.trans v⟩
  have sq : Stable (minus n f) (near (plus n f) Fold.Linked R) := by
    rintro a _ b _ e ⟨q,m,u,z,c,v⟩
    exact ⟨q,m,u,z,c,e.symm.trans v⟩
  refine Nat.le_trans (count_mono (q:=R) (fun p m u => ⟨p,m,u,rfl⟩))
    (Nat.le_trans (h.bound sp sq (sheet_cut hn supp R)) (count_mono ?_))
  rintro y _ ⟨a,_,⟨p,mp,u,e⟩,z,c,d⟩
  have s := supp p (List.mem_append.mpr (.inl mp))
  refine ⟨p,mp,u,(p.1+z.1-a.1,p.2+z.2-a.2),?_,d.trans ?_⟩
  · unfold NW at s
    unfold close at c
    simp only [close]; omega
  unfold NW at s
  unfold close at c
  simp only [Fold.phase,Prod.mk.injEq] at e ⊢
  omega

end GuardStrips.SquareHall.Layer
