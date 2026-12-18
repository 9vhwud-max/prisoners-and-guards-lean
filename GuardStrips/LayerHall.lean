import GuardStrips.LayerScale
import GuardStrips.FoldExamplePack

/-! # Passing a multi-sheet certificate back to an ordinary active cut

A fractional plan for a single cut need not work on its subcuts.
Each test uses the actual insertion multiset after pruning and packing. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

open RigidCut Wing Normal Arms

variable {n d k : Nat} {f : Field} {Q : Point → Prop} {D : List Point} {bs : List Sheet}

noncomputable abbrev demand (n : Nat) (f : Field) (Q : Point → Prop) :=
  plus (side n) (FoldHall.edit n f Q)

noncomputable abbrev funds (n : Nat) (f : Field) (Q : Point → Prop) :=
  count (minus n f) (near (requests n f) (Active n f) Q)

theorem packed_perm (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    (demand n f Q).Perm ((plus n (prune n f Q)).map (pack n)) := by
  have nd : ((plus n (prune n f Q)).map (pack n)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (by
      intro p q ne eq
      exact ne (pack_inj hn p q eq)) (extras_nodup _ _ _))
  apply (List.perm_ext_iff_of_nodup (extras_nodup _ _ _) nd).mpr
  intro x
  rw [List.mem_map]
  refine ⟨Ledge.insert_source,?_⟩
  rintro ⟨p,m,rfl⟩
  exact to_pack hn (pruned_interior hn ok Q) m

theorem demand_length (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    (demand n f Q).length = count (requests n f) Q := by
  rw [(packed_perm hn ok Q).length_eq,List.length_map]
  exact TraceCut.tally (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _) (fun _ => prune_plus)

theorem full_scale (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p)
    (all : requests n f = plus n f) :
    Scaled (plus n f) (demand n f (fun _ => True)) 1 := by
  let g := prune n f (fun _ => True)
  have perm : (plus n g).Perm (plus n f) := by
    apply (List.perm_ext_iff_of_nodup (extras_nodup _ _ _) (extras_nodup _ _ _)).mpr
    intro p
    simp only [g,prune_plus,all,and_true]
  intro P
  rw [Nat.one_mul,reorder ((packed_perm hn ok _).trans (perm.map (pack n)))]
  suffices ∀ xs : List Point, xs ⊆ plus n f →
      count (xs.map (pack n)) (fun p => P (Fold.phase p)) =
        count xs (fun p => P (Fold.phase p)) from this _ (fun _ h => h)
  classical
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro sub
    have h := nw x (List.mem_append.mpr (.inl (sub List.mem_cons_self)))
    simp only [List.map_cons,count_cons,FoldExample.nw_shift h,FoldExample.shift_phase,
      ih (fun _ u => sub (List.mem_cons_of_mem _ u))]

theorem cut (hn : 20≤n) (ok : legal n f)
    (h : Funded (demand n f Q) (funds n f Q + d)) :
    count (requests n f) Q ≤ funds n f Q + d := by
  rw [← demand_length hn ok]
  exact h.bound

theorem shortfall (hn : 20≤n) (ok : legal n f)
    (bad : funds n f Q + d < count (requests n f) Q)
    (r : Room (demand n f Q) D) (s : Schedule (demand n f Q) D k bs) :
    k * (funds n f Q + d + 1) ≤ (bs.flatMap Sheet.del).length := by
  rw [← demand_length hn ok] at bad
  exact Nat.le_trans (Nat.mul_le_mul_left k bad) (transport r s)

def Certified (n : Nat) (f : Field) (Q : Point → Prop) (d : Nat) :=
  FoldHall.Covered n f Q d ∨ Funded (demand n f Q) (funds n f Q + d)

theorem mixed (hn : 20≤n) (ok : legal n f) (h : Certified n f Q d) :
    count (requests n f) Q ≤ funds n f Q + d :=
  h.elim (FoldHall.cut hn ok) (cut hn ok)

theorem matching (hn : 20≤n) (ok : legal n f) (h : ∀ Q, Certified n f Q d) :
    Nonempty (Matching (requests n f) (minus n f) (Active n f) d) :=
  hall (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) (fun Q => mixed hn ok (h Q))

/-- This sufficient condition only needs certificates on circuits.
It is not a statement of unconditional regular Hall. -/
theorem regular (h : ∀ n, 20≤n → ∀ f, legal n f → ∀ Q,
    Circuit (requests n f) (minus n f) (Active n f) Q → Certified n f Q 0) : RegularHall := by
  apply active_iff.mp
  intro n hn f ok Q
  rw [Nat.add_zero]
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨T,_,c⟩ := circuit_inside (xs:=requests n f)
    (select_nodup (extras_nodup _ _ _) _) bad
  have v := mixed hn ok (h n hn f ok T c)
  unfold funds at v
  have := c.balance
  omega

theorem fifth (h : ∀ n, 20≤n → ∀ f, legal n f → ∀ Q,
    Circuit (requests n f) (minus n f) (Active n f) Q → Certified n f Q 0)
    (sparse : ∃ F, Near F ∧ SmallArea (fun n => (plus n (F n)).length + (minus n (F n)).length)) :
    Fifth Digits.square :=
  fifth_iff_hall.mpr ⟨regular h,sparse⟩

end GuardStrips.SquareHall.Layer
