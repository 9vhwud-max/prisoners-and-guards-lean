import GuardStrips.RigidCutCircuit

/-! # Minimum deletion costs at the first positive edit

The alternatives here are *all* legal NW boards of the same order.
They need not be obtained by undo, use the original deletion support,
or even retain any of the original requests. At the critical size every
improvement is canonical. Removing one request from a canonical edit
does not decrease its minimum deletion cost. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings
set_option maxHeartbeats 1200000

structure Edit (n : Nat) (g : Field) : Prop where
  ok : legal n g
  support : ∀ p ∈ changeSet n g (reference n), NW n p

/-- Exact minimum over all NW completions of a prescribed request set. -/
def Minimum (n : Nat) (P : Point → Prop) (k : Nat) :=
  (∃ g, Edit n g ∧ (∀ q, q ∈ plus n g ↔ P q) ∧ (minus n g).length = k) ∧
  (∀ g, Edit n g → (∀ q, q ∈ plus n g ↔ P q) → k ≤ (minus n g).length)

noncomputable def drop (n : Nat) (f : Field) (p : Point) :=
  undo n f (fun q => q=p) (fun _ => False)

variable {n : Nat} {f g : Field} {p q : Point}

theorem drop_plus : q ∈ plus n (drop n f p) ↔ q ∈ plus n f ∧ q ≠ p :=
  undo_plus

theorem drop_minus : q ∈ minus n (drop n f p) ↔ q ∈ minus n f := by
  rw [drop,undo_minus]
  simp

theorem lengths {X Y : List Point} (hx : X.Nodup) (hy : Y.Nodup)
    (e : ∀ q, q ∈ X ↔ q ∈ Y) : X.length = Y.length :=
  Nat.le_antisymm (hx.length_le_of_subset (fun q => (e q).mp))
    (hy.length_le_of_subset (fun q => (e q).mpr))

theorem drop_del (n : Nat) (f : Field) (p : Point) :
    (minus n (drop n f p)).length = (minus n f).length :=
  lengths (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => drop_minus)

theorem drop_add (m : p ∈ plus n f) :
    (plus n (drop n f p)).length + 1 = (plus n f).length := by
  have e : (plus n (drop n f p)).length = count (plus n f) (fun q => q ≠ p) := by
    apply lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
    intro q
    rw [mem_select,drop_plus]
  have l : count (plus n f) (fun q => q=p) ≤ 1 := singleton_le (extras_nodup _ _ _) _
  have u : 0 < count (plus n f) (fun q => q=p) := count_pos.mpr ⟨p,m,rfl⟩
  have eq := count_complement (plus n f) (fun q => q=p)
  change (plus n (drop n f p)).length = count (plus n f) (fun q => ¬ q=p) at e
  omega

variable (c : Canonical n f)
include c

theorem size : (plus n f).length = (minus n f).length + 1 := by
  have e : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have := c.one
  omega

/-- A competing win must be at least as large on *both* sides. The
deletion inequality uses one-site thinning, not just the length comparison. -/
theorem lower (win : Win n g) :
    (plus n f).length ≤ (plus n g).length ∧ (minus n f).length ≤ (minus n g).length := by
  have hf := size c
  have e : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance win.1 (BandRepair.repaired_legal n c.large)
  have hg := win.2.2
  generalize eq : (plus n g).length = k
  induction k using Nat.strongRecOn generalizing g with
  | ind k ih =>
    have l := c.least g win
    change (plus n f ++ minus n f).length ≤ (plus n g ++ minus n g).length at l
    rw [List.length_append,List.length_append] at l
    by_cases small : (minus n f).length ≤ (minus n g).length
    · omega
    obtain ⟨x,m⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (plus n g).length by omega)
    have ok : legal n (drop n g x) := safe_undo c.large win.1
      (fun _ _ _ _ _ h => False.elim h)
    have s : ∀ q ∈ changeSet n (drop n g x) (reference n), NW n q := by
      intro q mq
      apply win.2.1
      exact List.mem_append.mpr ((List.mem_append.mp mq).imp
        (fun v => (drop_plus.mp v).1) drop_minus.mp)
    have b : total n (drop n g x) + (minus n (drop n g x)).length =
        total n (reference n) + (plus n (drop n g x)).length :=
      balance ok (BandRepair.repaired_legal n c.large)
    have del := drop_del n g x
    have add := drop_add m
    have lt : total n (reference n) < total n (drop n g x) := by omega
    have v := ih (plus n (drop n g x)).length (by omega) (g:=drop n g x)
      ⟨ok,s,lt⟩ b lt rfl
    omega

theorem substitution (e : Edit n g) (small : (plus n g).length < (plus n f).length) :
    (plus n g).length ≤ (minus n g).length := by
  have b : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance e.ok (BandRepair.repaired_legal n c.large)
  exact Nat.le_of_not_gt fun win =>
    Nat.not_le.mpr small (lower c (g:=g) ⟨e.ok,e.support,by omega⟩).1

theorem transfer (win : Win n g) (small : (plus n g).length ≤ (plus n f).length) :
    Canonical n g := by
  obtain ⟨_,h⟩ := lower c win
  have b : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance win.1 (BandRepair.repaired_legal n c.large)
  have := size c
  have := win.2.2
  refine ⟨c.large,c.residue,win.1,win.2.1,win.2.2,?_⟩
  intro r v
  refine Nat.le_trans ?_ (c.least r v)
  change (plus n g ++ minus n g).length ≤ (plus n f ++ minus n f).length
  rw [List.length_append,List.length_append]
  omega

theorem full_minimum : Minimum n (fun q => q ∈ plus n f) (minus n f).length := by
  refine ⟨⟨f,⟨c.ok,c.support⟩,fun _ => Iff.rfl,rfl⟩,?_⟩
  intro g e h
  have l : (plus n g).length = (plus n f).length :=
    lengths (extras_nodup _ _ _) (extras_nodup _ _ _) h
  have := size c
  have b : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance e.ok (BandRepair.repaired_legal n c.large)
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_le.mpr lt (lower c (g:=g) ⟨e.ok,e.support,by omega⟩).2

theorem dropped (p : Point) : Edit n (drop n f p) := by
  refine ⟨safe_undo c.large c.ok (fun _ _ _ _ _ h => False.elim h),?_⟩
  intro q mq
  apply c.support
  exact List.mem_append.mpr ((List.mem_append.mp mq).imp
    (fun v => (drop_plus.mp v).1) drop_minus.mp)

theorem coatom (m : p ∈ plus n f) :
    Minimum n (fun q => q ∈ plus n f ∧ q ≠ p) (minus n f).length := by
  refine ⟨⟨drop n f p,dropped c p,fun _ => drop_plus,drop_del _ _ _⟩,?_⟩
  intro g e h
  have eq : (plus n g).length = (plus n (drop n f p)).length :=
    lengths (extras_nodup _ _ _) (extras_nodup _ _ _) (fun q => (h q).trans drop_plus.symm)
  have := size c
  have := drop_add m
  have := substitution c e (by omega)
  omega

end GuardStrips.SquareHall.RigidCut.Cost
