import GuardStrips.FoldExample
import GuardStrips.FoldHall
import GuardStrips.RigidCutCrowd

/-! # The two negative examples also refute universal zero-budget coverage

On an all-NW full cut with no unused holes, pruning changes neither
list of edits. Packing adds (20,20) to both lists. Transfer the local
test back to the source instead of evaluating a 9800 by 9800 board.
-/
namespace GuardStrips.SquareHall.RigidCut.FoldExample
open Rings Hall Wing Normal
set_option maxHeartbeats 2200000
variable {n : Nat} {f : Field} {p q : Point}

def shift (p : Point) : Point := (p.1+20,p.2+20)

theorem nw_shift (m : NW n p) : pack n p = shift p := by
  unfold NW at m
  rw [pack_eq (cells_mem.mpr ⟨by omega,by omega⟩)]
  have t : offset n p = 20 := by
    simp [offset,start,origin,high,show ¬n ≤ 2*p.1 by omega,show ¬n ≤ 2*p.2 by omega]
  simp only [shift,t,level,Prod.mk.injEq]
  omega

theorem shift_phase (p : Point) : Fold.phase (shift p) = Fold.phase p := by
  simp only [shift,Fold.phase,Prod.mk.injEq]
  omega

private theorem packed_hole (hn : 20 ≤ n) (i : Interior n f) (m : p ∈ minus n f) :
    pack n p ∈ minus (side n) (packed n f) := by
  have h : p ∈ changeSet n f (reference n) := List.mem_append.mpr (.inr m)
  have mem := change_mem h
  have eq := pack_agrees mem (i.support p h)
  have src := plant_image (b:=reference (side n)) i.ok
    (BandRepair.repaired_legal n hn) (pack_inj hn) mem eq
  have bound := cells_mem.mp (pack_mem mem)
  obtain ⟨_,_,one,zero⟩ := holes_mem.mp m
  exact holes_mem.mpr ⟨bound.1,bound.2,eq.trans one,src.trans zero⟩

/-- The source and destination may have different sizes. Only the two
image relations are needed for this transport. -/
private theorem transfer {N : Nat} {g : Field} {s : Point → Prop}
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p)
    (add : ∀ a, a ∈ plus N g ↔ ∃ p ∈ plus n f, shift p = a)
    (del : ∀ a, a ∈ minus N g ↔ ∃ p ∈ minus n f, shift p = a)
    (zero : Fold.savings n f = 0)
    (ok : Fold.Admissible N g s) (budget : Fold.loss N g s ≤ Fold.savings N g + 0) :
    Fold.Admissible n f (fun _ => True) := by
  have empty : Fold.savings N g = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨a,ma,b,mb,t,u,x,y⟩ := count_pos.mp pos
    obtain ⟨p,mp,rfl⟩ := (del a).mp ma
    obtain ⟨q,mq,rfl⟩ := (del b).mp mb
    simp only [shift] at x y
    have bad : 0 < Fold.savings n f :=
      count_pos.mpr ⟨p,mp,q,mq,t,u,by omega,by omega⟩
    omega
  have all (a : Point) (ma : a ∈ plus N g) : s a := by
    apply Classical.byContradiction
    intro no
    have h : 0 < Fold.loss N g s := count_pos.mpr ⟨a,ma,no⟩
    omega
  have same (x y : Nat) :
      Fold.pattern N g s (x+20) (y+20) = Fold.pattern n f (fun _ => True) x y := by
    have erased : Fold.erases N g (x+20,y+20) ↔ Fold.erases n f (x,y) := by
      change Fold.erases N g (shift (x,y)) ↔ _
      constructor
      · rintro ⟨a,m,e⟩
        obtain ⟨q,h,rfl⟩ := (del a).mp m
        rw [shift_phase,shift_phase] at e
        exact ⟨q,h,e⟩
      · rintro ⟨q,m,e⟩
        exact ⟨shift q,(del _).mpr ⟨q,m,rfl⟩,by rw [shift_phase,shift_phase,e]⟩
    have inserted : Fold.inserts N g s (x+20,y+20) ↔
        Fold.inserts n f (fun _ => True) (x,y) := by
      change Fold.inserts N g s (shift (x,y)) ↔ _
      constructor
      · rintro ⟨a,m,_,e⟩
        obtain ⟨p,h,rfl⟩ := (add a).mp m
        rw [shift_phase,shift_phase] at e
        exact ⟨p,h,trivial,e⟩
      · rintro ⟨p,m,_,e⟩
        have t := (add (shift p)).mpr ⟨p,m,rfl⟩
        exact ⟨_,t,all _ t,by rw [shift_phase,shift_phase,e]⟩
    have ref : template (x+20) (y+20) = template x y := template_period x y 2
    classical
    simp only [Fold.pattern,erased,inserted,ref]
  intro p mp _ z near
  have m := (add (shift p)).mpr ⟨p,mp,rfl⟩
  have r := nw p (List.mem_append.mpr (.inl mp))
  unfold NW at r
  unfold Fold.sees at near
  have h := ok _ m (all _ m) (shift z) (by simp only [Fold.sees,shift];omega)
  apply test_transfer rfl _ h
  intro i j _ _
  simp only [shift]
  rw [show z.1+20+i-1=z.1+i-1+20 by omega,
    show z.2+20+j-1=z.2+j-1+20 by omega,same]

theorem unpack (hn : 20 ≤ n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p)
    (all : requests n f = plus n f)
    (used : ∀ q ∈ minus n f, near (requests n f) (Active n f) (fun _ => True) q)
    (zero : Fold.savings n f = 0)
    (h : FoldHall.Covered n f (fun _ => True) 0) :
    Fold.Admissible n f (fun _ => True) := by
  obtain ⟨s,_,a,b⟩ := h
  have i := pruned_interior hn ok (fun _ => True)
  apply transfer nw _ _ zero a b
  · intro x
    constructor
    · intro m
      obtain ⟨p,t,rfl⟩ := Ledge.insert_source m
      have k := (prune_plus.mp t).1
      rw [all] at k
      exact ⟨p,k,(nw_shift (nw _ (List.mem_append.mpr (.inl k)))).symm⟩
    · rintro ⟨p,m,rfl⟩
      rw [← nw_shift (nw _ (List.mem_append.mpr (.inl m)))]
      exact to_pack hn i (prune_plus.mpr ⟨all.symm ▸ m,trivial⟩)
  · intro x
    constructor
    · intro m
      obtain ⟨q,t,rfl⟩ := Ledge.remove_source m
      have k := (prune_minus.mp t).1
      exact ⟨q,k,(nw_shift (nw _ (List.mem_append.mpr (.inr k)))).symm⟩
    · rintro ⟨q,m,rfl⟩
      rw [← nw_shift (nw _ (List.mem_append.mpr (.inr m)))]
      exact packed_hole hn i (prune_minus.mpr ⟨m,used q m⟩)

theorem not_covered {e : Example} {a m : Nat} (h : Result e a a m 0) :
    ¬FoldHall.Covered 120 (board e) (fun _ => True) 0 := by
  intro yes
  have t := h.original
  have u := unpack (by decide) t.legal t.nw (t.req.trans t.add.symm)
    (by rw [t.del,t.req];exact t.active) h.credit yes
  have contra := h.mandatory _ u
  simp [Fold.loss] at contra

theorem small_not_covered : ¬FoldHall.Covered 120 (board small) (fun _ => True) 0 :=
  not_covered small_tight

theorem marked_not_covered : ¬FoldHall.Covered 120 (board marked) (fun _ => True) 0 :=
  not_covered marked_tight

end GuardStrips.SquareHall.RigidCut.FoldExample
