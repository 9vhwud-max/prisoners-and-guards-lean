import GuardStrips.RigidCutActive

/-! # A whole-board circuit on a pruned edge set -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {p q : Point}

theorem singleton_le {xs : List Point} (h : xs.Nodup) (x : Point) :
    count xs (fun z => z=x) ≤ 1 :=
  (select_nodup h (fun z => z=x)).length_le_of_subset
    (show select xs (fun z => z=x) ⊆ [x] from fun _ m => List.mem_singleton.mpr (mem_select.mp m).2)

namespace Canonical
variable (c : Canonical n f)
include c

theorem one : total n f = total n (reference n) + 1 := by
  have a : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have g := c.gain
  obtain ⟨p,m⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (plus n f).length by omega)
  have k : 0 < count (plus n f) (fun z => z=p) := count_pos.mpr ⟨p,m,rfl⟩
  have h := c.exchange (D:=fun z => z=p) (F:=fun _ => False)
    (safe_undo c.large c.ok (fun _ _ _ _ _ h => False.elim h)) (by omega)
  have l := singleton_le (extras_nodup n f (reference n)) p
  change count (plus n f) (fun z => z=p) ≤ 1 at l
  omega

theorem cover (hq : q ∈ minus n f) : near (requests n f) (Active n f) (fun _ => True) q := by
  apply Classical.byContradiction
  intro no
  have h := c.strict (D:=fun _ => False) (F:=fun z => z=q)
    (safe_undo c.large c.ok (by
      intro p hp z _ _ e link
      subst z
      exact no ⟨p,c.regular_all.symm ▸ hp,trivial,link⟩))
    (count_pos.mpr ⟨q,hq,rfl⟩)
  rw [count_false] at h
  omega

theorem circuit {R : Point → Point → Prop} (s : ∀ p q, Active n f p q → R p q) :
    Circuit (requests n f) (minus n f) R (fun _ => True) := by
  have a : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have g := c.one
  have h : count (minus n f) (near (requests n f) R (fun _ => True)) =
      (minus n f).length := by
    rw [count_congr (q:=fun _ => True) (by
      intro y hy
      obtain ⟨z,m,_,l⟩ := c.cover hy
      exact iff_true_intro ⟨z,m,trivial,s _ _ l⟩),count_true]
  refine ⟨select_nodup (extras_nodup _ _ _) _,by rw [h,count_true,c.regular_all];omega,?_⟩
  rintro A _ ⟨x,mx,_,b⟩
  rw [c.regular_all] at mx ⊢
  have u : 0 < count (plus n f) (fun p => ¬A p) := count_pos.mpr ⟨x,mx,b⟩
  have bound := c.exchange (D:=fun p => ¬A p) (F:=fun q => ¬near (plus n f) R A q)
    (safe_undo c.large c.ok (by
      intro p hp q _ keep restore edge
      exact restore ⟨p,hp,Classical.not_not.mp keep,s _ _ edge⟩)) (by omega)
  have := count_complement (plus n f) A
  have := count_complement (minus n f) (near (plus n f) R A)
  omega

theorem active_circuit :
    Circuit (requests n f) (minus n f) (Active n f) (fun _ => True) :=
  c.circuit (fun _ _ h => h)

theorem obstruction : Bridge.Obstruction n f (fun _ => True) := by
  have v := c.circuit (fun _ _ h => active_close h)
  have d := Nat.lt_of_succ_le (Nat.le_of_eq v.balance.symm)
  exact ⟨c.large,c.residue,c.ok,c.support,v,joint_hits c.large c.ok _ d,
    Bridge.must_touch c.large c.ok d,Bridge.bank_or_core Ledge.checked c.large c.ok d,
    Bridge.install_one c.large c.ok v⟩

end Canonical

theorem obstruction_iff : ¬RegularHall ↔
    ∃ n f, Canonical n f ∧ Bridge.Obstruction n f (fun _ => True) := by
  rw [canonical_iff]
  exact ⟨fun ⟨n,f,c⟩ => ⟨n,f,c,c.obstruction⟩,fun ⟨n,f,c,_⟩ => ⟨n,f,c⟩⟩

end GuardStrips.SquareHall.RigidCut
