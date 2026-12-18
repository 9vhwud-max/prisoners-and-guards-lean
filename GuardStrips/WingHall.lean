import GuardStrips.WingTransfer

/-! # One injection for both asymmetric wings

Any selected regular additions at signed offsets at most −4 or at
least 9 pass Hall, on every legal square. The two sets of images lie
at offsets at most 0 and at least 5, respectively. The stronger local
test uses only agreement on the halo and a common translation there.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Hall

variable {n : Nat} {f : Field}

/-- A transferable family of additions cannot beat its true neighbourhood. -/
theorem movable_cut (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop)
    (sel : ∀ p ∈ plus n f, A p → movable n p) :
    count (plus n f) A ≤ count (minus n f) (near (plus n f) close A) := by
  let g := splice n (reference n) f A
  have old : legal n (reference n) := BandRepair.repaired_legal n hn
  have add (p : Point) (hp : p ∈ plus n g) : movable n p := by
    obtain ⟨_,_,v,u⟩ := extras_mem.mp hp
    unfold g splice at v
    split at v
    · rename_i hit
      exact sel p hit.1 hit.2
    split at v <;> omega
  have same (q : Point) (h : q ∈ changeSet n g (reference n)) : agrees n q := by
    have mem := change_mem h
    rcases List.mem_append.mp h with a|a
    · exact ((add q a).2 q mem (by unfold close; omega)).1
    obtain ⟨_,_,u,v⟩ := holes_mem.mp a
    unfold g splice at v
    split at v
    · omega
    split at v
    · rename_i hit
      obtain ⟨p,hp,selp,c⟩ := hit.2
      exact ((sel p hp selp).2 q mem c).1
    omega
  have upper := no_gain hn (splice_legal old ok A) add same
  have balance : total n g + count (minus n f) (near (plus n f) close A) =
      total n (reference n) + count (plus n f) A := splice_count old ok A
  unfold g at *
  omega

theorem movable_condition (hn : 20 ≤ n) (ok : legal n f) (B : Point → Prop)
    (sel : ∀ p ∈ plus n f, B p → movable n p) :
    Condition (select (plus n f) B) (minus n f) close 0 := by
  intro A
  rw [count_select,Nat.add_zero]
  apply Nat.le_trans (movable_cut hn ok (fun p => B p ∧ A p) (fun p h t => sel p h t.1))
  apply count_mono
  rintro q _ ⟨p,hp,⟨b,a⟩,c⟩
  exact ⟨p,mem_select.mpr ⟨hp,b⟩,a,c⟩

theorem wing_condition (hn : 20 ≤ n) (ok : legal n f) :
    Condition (select (plus n f) (fun p => regular n p ∧ outer n p)) (minus n f) close 0 :=
  movable_condition hn ok _ (fun _ _ t => outer_movable t.1 t.2)

/-- A single injection with two disjoint prescribed ranges. -/
theorem wing_matching (hn : 20 ≤ n) (ok : legal n f) :
    ∃ J : Point → Point,
      (∀ p ∈ plus n f, regular n p → outer n p →
        J p ∈ minus n f ∧ close p (J p) ∧
          (delta n p ≤ -4 → delta n (J p) ≤ 0) ∧ (9 ≤ delta n p → 5 ≤ delta n (J p))) ∧
      (∀ p ∈ plus n f, regular n p → outer n p →
       ∀ q ∈ plus n f, regular n q → outer n q → J p = J q → p=q) := by
  obtain ⟨J,a,b⟩ := perfect (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _)
    (wing_condition hn ok)
  refine ⟨J,?_,?_⟩
  · intro p hp r o
    obtain ⟨m,c⟩ := a p (mem_select.mpr ⟨hp,r,o⟩)
    have := delta_step (n:=n) c
    exact ⟨m,c,by omega,by omega⟩
  · exact fun p hp rp op q hq rq oq =>
      b p (mem_select.mpr ⟨hp,rp,op⟩) q (mem_select.mpr ⟨hq,rq,oq⟩)

theorem wing_bounds (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop) :
    count (plus n f) (fun p => regular n p ∧ A p ∧ delta n p ≤ -4) ≤
      count (minus n f) (fun q => near (plus n f) close A q ∧ delta n q ≤ 0) ∧
    count (plus n f) (fun p => regular n p ∧ A p ∧ 9 ≤ delta n p) ≤
      count (minus n f) (fun q => near (plus n f) close A q ∧ 5 ≤ delta n q) := by
  constructor
  · refine Nat.le_trans (movable_cut hn ok _ (fun _ _ t => outer_movable t.1 (.inl t.2.2))) ?_
    apply count_mono
    rintro q _ ⟨p,h,⟨_,a,d⟩,c⟩
    have := delta_step (n:=n) c
    exact ⟨⟨p,h,a,c⟩,by omega⟩
  · refine Nat.le_trans (movable_cut hn ok _ (fun _ _ t => outer_movable t.1 (.inr t.2.2))) ?_
    apply count_mono
    rintro q _ ⟨p,h,⟨_,a,d⟩,c⟩
    have := delta_step (n:=n) c
    exact ⟨⟨p,h,a,c⟩,by omega⟩

noncomputable abbrev requests (n : Nat) (f : Field) := select (plus n f) (regular n)

/-- Only nontransportable sites can contribute to a Hall deficit. -/
theorem loss_bound (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop) :
    count (requests n f) A ≤ count (minus n f) (near (requests n f) close A) +
      count (requests n f) (fun p => ¬movable n p ∧ A p) := by
  have e := count_split (requests n f) (movable n) A
  rw [count_select (requests n f) (fun p => ¬movable n p)] at e
  rw [← e]
  apply Nat.add_le_add_right
  rw [count_select,count_select]
  refine Nat.le_trans (movable_cut hn ok _ (fun _ _ t => t.2.1)) ?_
  apply count_mono
  rintro q _ ⟨p,h,⟨r,_,a⟩,c⟩
  exact ⟨p,mem_select.mpr ⟨h,r⟩,a,c⟩

theorem violation_hits (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop)
    (bad : count (minus n f) (near (requests n f) close A) < count (requests n f) A) :
    ∃ p ∈ requests n f, A p ∧ -3 ≤ delta n p ∧ delta n p ≤ 8 ∧ ¬movable n p := by
  have := loss_bound hn ok A
  obtain ⟨p,h,off,a⟩ := count_pos.mp (show 0 < count (requests n f)
    (fun p => ¬movable n p ∧ A p) by omega)
  have e : ¬outer n p := fun d => off (outer_movable (mem_select.mp h).2 d)
  unfold outer at e
  exact ⟨p,h,a,by omega,by omega,off⟩

end GuardStrips.SquareHall.Wing
