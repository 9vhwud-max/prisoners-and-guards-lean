import GuardStrips.HearthLink
import GuardStrips.HearthScan
import GuardStrips.HallFinite
import GuardStrips.HearthCheck

/-! A Hall test on the seven central lines using only holes at -4 through 5.
No other site on the square is required to follow the reference. -/
namespace GuardStrips.Hearth
open Rings SquareHall SquareHall.Normal Hall
open Ledge (remove_source)
open SquareHall.Wing (delta delta_eq)
set_option maxHeartbeats 1200000
attribute [local irreducible] test potential

variable {n : Nat} {f : Field}

private theorem start_count (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) :
    (plus n f).length ≤ count (both n) (fun p => p ∈ plus (side n) (packed n f)) := by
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
    exact ⟨in_both mem (a _ hp),extras_mem.mpr ⟨bound.1,bound.2,src.trans one,eq.trans zero⟩⟩
  · intro x _ _ y _ _ e; exact pack_inj hn x y e

private theorem end_count :
    count (both n) (fun p => p ∈ minus (side n) (packed n f)) ≤
      count (minus n f) (flank n) := by
  have h : select (both n) (fun p => p ∈ minus (side n) (packed n f)) ⊆
      (select (minus n f) (flank n)).map (pack n) := by
    intro p m
    obtain ⟨b,d⟩ := mem_select.mp m
    obtain ⟨q,hq,e⟩ := remove_source d
    apply List.mem_map.mpr
    refine ⟨q,mem_select.mpr ⟨hq,?_⟩,e⟩
    have c : q ∈ changeSet n f (reference n) := List.mem_append.mpr (.inr hq)
    have eq := delta_eq (change_mem c)
    rw [e] at eq
    have r := (both_mem b).2
    unfold flank
    omega
  simpa only [count,List.length_map] using (select_nodup (both_nd n) _).length_le_of_subset h

theorem within (cert : test = true) (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, mid n p) :
    (plus n f).length ≤ count (minus n f) (flank n) := by
  apply Nat.le_trans (start_count hn g a)
  refine Nat.le_trans ?_ end_count
  have c : count (both n) (onSite (packed n f)) ≤
      count (both n) (onSite (reference (side n))) := by
    rw [both,count_eq,count_eq]
    exact cost_bound hn g a cert
  have h := count_balance n f
  omega

def active (n : Nat) (p : Point) := regular n p ∧ mid n p
noncomputable abbrev asks (n : Nat) (f : Field) := select (plus n f) (active n)
noncomputable abbrev pays (n : Nat) (f : Field) := select (minus n f) (flank n)

theorem reduction (cert : test = true) (hn : 20≤n) (ok : legal n f) :
    Condition (asks n f) (pays n f) close 0 := by
  intro u
  let A := fun p => active n p ∧ u p
  let g := splice n (reference n) f A
  have ins (p : Point) : p ∈ plus n g ↔ p ∈ plus n f ∧ A p := by
    obtain ⟨x,y⟩ := p
    simp only [g,plus,extras_mem,splice]
    have h1 := @holes_mem n (reference n) f (x,y)
    have h2 := @extras_mem n (reference n) f (x,y)
    have eq : near (holes n (reference n) f) close A (x,y) ↔ near (plus n f) close A (x,y) := by rfl
    simp only at h1 h2
    split
    · grind
    · split <;> grind
  have del (p : Point) : p ∈ minus n g ↔
      p ∈ minus n f ∧ near (plus n f) close A p := by
    obtain ⟨x,y⟩ := p
    simp only [g,minus,holes_mem,splice]
    have h1 := @holes_mem n (reference n) f (x,y)
    have h2 := @extras_mem n (reference n) f (x,y)
    have eq : near (holes n (reference n) f) close A (x,y) ↔ near (plus n f) close A (x,y) := by rfl
    simp only at h1 h2
    split
    · grind
    · split <;> grind
  have add (p : Point) (hp : p ∈ plus n g) : regular n p := ((ins p).mp hp).2.1.1
  have interior : Interior n g := by
    refine ⟨splice_legal (BandRepair.repaired_legal n hn) ok A,add,?_⟩
    intro p hp
    rcases List.mem_append.mp hp with e|e
    · exact safe_of_near (add p e) (by unfold close;omega)
    obtain ⟨z,hz,r,c⟩ := ((del p).mp e).2
    exact safe_of_near r.1.1 c
  have r := within cert hn interior (fun p hp => ((ins p).mp hp).2.1.2)
  rw [Nat.add_zero]
  have b : count (asks n f) u ≤ (plus n g).length := by
    rw [← count_true]
    apply inject_count (select_nodup (extras_nodup _ _ _) _) id
    · intro p hp m
      obtain ⟨v,z⟩ := mem_select.mp hp
      exact ⟨(ins _).mpr ⟨v,z,m⟩,trivial⟩
    · exact fun _ _ _ _ _ _ h => h
  refine Nat.le_trans b (Nat.le_trans r ?_)
  apply inject_count (holes_nodup _ _ _) id
  · intro p hp m
    obtain ⟨a,x,z,w,e⟩ := (del p).mp hp
    exact ⟨mem_select.mpr ⟨a,m⟩,x,mem_select.mpr ⟨z,w.1⟩,w.2,e⟩
  · exact fun _ _ _ _ _ _ h => h

theorem core_hall (hn : 20≤n) (ok : legal n f) :
    Condition (asks n f) (pays n f) close 0 :=
  reduction checked hn ok

theorem core_matching (hn : 20≤n) (ok : legal n f) :
    Nonempty (Matching (asks n f) (pays n f) close 0) :=
  hall (select_nodup (extras_nodup _ _ _) _) (select_nodup (holes_nodup _ _ _) _)
    (core_hall hn ok)

end GuardStrips.Hearth
