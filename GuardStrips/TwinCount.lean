import GuardStrips.BankSharp
import GuardStrips.RigidCutBanks

/-! # Positive-interface matching with the two exceptional twin types reserved

The scan deletes two positions per period from the objective only.
All regular additions of signed offset 4 through 8 are still counted.
After packing, the surviving holes pull back to actual eligible holes
that are not of either exceptional type. Active pruning gives the
result simultaneously for every requested Hall subset.
-/
namespace GuardStrips.Twin
open Rings SquareHall SquareHall.Normal SquareHall.Wing SquareHall.RigidCut Hall
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field}

def Rare (p : Point) := (p.1=p.2+9 ∧ p.2%10=7) ∨ (p.1=p.2+10 ∧ p.2%10=2)

def Certificate (n : Nat) : Prop :=
  ∀ g, Interior n g → (∀ p ∈ plus n g, Bridge.belt n p) →
    count (Ledge.scan false (10*Ledge.laps n)) (fun p => Ledge.onSite (packed n g) p ∧ ¬Rare p) ≤
    count (Ledge.scan false (10*Ledge.laps n))
      (fun p => Ledge.onSite (reference (side n)) p ∧ ¬Rare p)

noncomputable def strip (n : Nat) :=
  select (Ledge.scan false (10*Ledge.laps n)) (fun p => ¬Rare p)

theorem rare_iff {p : Point} (m : p ∈ cells n) : Rare (pack n p) ↔ Bank.rare n p := by
  unfold Rare Bank.rare phase
  rw [delta_eq m]
  omega

private theorem in_strip {p : Point} (h : p ∈ cells n) (b : Bridge.belt n p) :
    pack n p ∈ strip n := by
  obtain ⟨u,v,x,y,e⟩ := Ledge.pack_region h
  have := delta_eq h
  unfold Bridge.belt at b
  rw [strip,mem_select,Ledge.scan_mem]
  refine ⟨⟨(pack n p).2-10,by omega,(pack n p).1-(pack n p).2-2,by omega,
    by apply Prod.ext <;> simp [Ledge.loc] <;> omega⟩,?_⟩
  unfold Rare; omega

private theorem subset {p : Point} (h : p ∈ strip n) : p ∈ Ledge.both n :=
  List.mem_append.mpr (.inl (mem_select.mp h).1)

private theorem start_count (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, Bridge.belt n p) :
    (plus n f).length ≤ count (strip n) (fun p => p ∈ plus (side n) (packed n f)) := by
  rw [← count_true]
  apply inject_count (extras_nodup n f _) (pack n)
  · intro p hp _
    have h : p ∈ changeSet n f (reference n) := List.mem_append.mpr (.inl hp)
    have mem := change_mem h
    have eq := pack_agrees mem (g.support p h)
    have src := plant_image (b:=reference (side n)) g.ok
      (BandRepair.repaired_legal n hn) (pack_inj hn) mem eq
    have bound := cells_mem.mp (pack_mem mem)
    obtain ⟨_,_,one,zero⟩ := extras_mem.mp hp
    exact ⟨in_strip mem (a _ hp),extras_mem.mpr ⟨bound.1,bound.2,src.trans one,eq.trans zero⟩⟩
  · intro x _ _ y _ _ e; exact pack_inj hn x y e

private theorem end_count :
    count (strip n) (fun p => p ∈ minus (side n) (packed n f)) ≤
      count (minus n f) (fun q => Ledge.flank n q ∧ ¬Bank.rare n q) := by
  have h : select (strip n) (fun p => p ∈ minus (side n) (packed n f)) ⊆
      (select (minus n f) (fun q => Ledge.flank n q ∧ ¬Bank.rare n q)).map (pack n) := by
    intro p m
    obtain ⟨b,d⟩ := mem_select.mp m
    obtain ⟨q,hq,e⟩ := Ledge.remove_source d
    have c : q ∈ changeSet n f (reference n) := List.mem_append.mpr (.inr hq)
    have nr : ¬Bank.rare n q := fun a =>
      (mem_select.mp b).2 (e ▸ (rare_iff (change_mem c)).mpr a)
    apply List.mem_map.mpr
    refine ⟨q,mem_select.mpr ⟨hq,?_,nr⟩,e⟩
    have eq := (Ledge.pack_region (change_mem c)).2.2.2.2
    rw [e] at eq
    have r := (Ledge.both_mem (subset b)).2
    unfold Ledge.flank
    omega
  have nd : (strip n).Nodup := select_nodup (Ledge.scan_nd _ _) _
  simpa only [count,List.length_map] using (select_nodup nd _).length_le_of_subset h

open Ledge in
theorem count_balance (n : Nat) (f : Field) :
    count (strip n) (onSite (packed n f)) + count (strip n) (fun p => p ∈ minus (side n) (packed n f)) =
    count (strip n) (onSite (reference (side n))) + count (strip n) (fun p => p ∈ plus (side n) (packed n f)) := by
  generalize eq : strip n = l
  have h : ∀ p ∈ l, p ∈ cells (side n) :=
    fun p hp => (both_mem (subset (eq.symm ▸ hp : p∈strip n))).1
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
      simp only [Ledge.onSite,Ledge.get,minus,plus,holes_mem,c.1,c.2,true_and,e,d,Nat.zero_ne_one,Nat.one_ne_zero,
        and_false,false_and,ite_true,ite_false] at s ⊢ <;> omega

theorem within (cert : Certificate n) (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, Bridge.belt n p) :
    (plus n f).length ≤ count (minus n f) (fun q => Ledge.flank n q ∧ ¬Bank.rare n q) := by
  apply Nat.le_trans (start_count hn g a)
  refine Nat.le_trans ?_ end_count
  have c : count (strip n) (Ledge.onSite (packed n f)) ≤
      count (strip n) (Ledge.onSite (reference (side n))) := by
    rw [strip,count_select,count_select]
    simpa only [and_comm] using cert f g a
  have h := count_balance n f
  omega

theorem active_bound (cert : Certificate n) (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) (fun p => Bridge.belt n p ∧ Q p) ≤
      count (minus n f) (fun q => activeBelt n f Q q ∧ ¬Bank.rare n q) := by
  let S := fun p => Bridge.belt n p ∧ Q p
  let g := prune n f S
  have add (p : Point) (hp : p ∈ plus n g) : regular n p :=
    (mem_select.mp (prune_plus.mp hp).1).2
  have interior : Interior n g := by
    refine ⟨prune_ok hn ok S,add,?_⟩
    intro p hp
    rcases List.mem_append.mp hp with e|e
    · exact safe_of_near (add p e) (by unfold close;omega)
    obtain ⟨z,hz,_,c⟩ := (prune_minus.mp e).2
    exact safe_of_near (mem_select.mp hz).2 (active_close c)
  have r := within cert hn interior (fun _ h => (prune_plus.mp h).2.1)
  refine Nat.le_trans ?_ (Nat.le_trans r ?_)
  · apply (select_nodup (select_nodup (extras_nodup _ _ _) _) _).length_le_of_subset
    exact fun _ m => prune_plus.mpr (mem_select.mp m)
  apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
  intro p hp
  obtain ⟨m,w,t⟩ := mem_select.mp hp
  obtain ⟨a,b⟩ := prune_minus.mp m
  exact mem_select.mpr ⟨a,⟨w,b⟩,t⟩

theorem belt_bound (cert : Certificate n) (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) (fun p => Bridge.belt n p ∧ Q p) ≤
      count (minus n f) (fun q => Bridge.beltH n f Q q ∧ ¬Bank.rare n q) := by
  refine Nat.le_trans (active_bound cert hn ok Q) (count_mono ?_)
  rintro y _ ⟨⟨r,x,m,u,e⟩,k⟩
  exact ⟨⟨r,x,m,u,active_close e⟩,k⟩

end GuardStrips.Twin
