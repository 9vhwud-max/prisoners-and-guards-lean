import GuardStrips.LayerModel
import GuardStrips.FoldCover

/-! # Colouring a source edit without spending a deletion twice

Retain whole colour classes. Every deletion within distance two of an
insertion must have its colour; insertions with a translated clash
must have different colours. The colours need not be contiguous. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings Hall
set_option maxHeartbeats 1600000

def part (xs : List Point) (c : Point → Nat) (i : Nat) :=
  xs.filter (fun p => decide (c p = i))

def piece (E H : List Point) (c : Point → Nat) (i : Nat) : Sheet :=
  ⟨part E c i,part H c i⟩

def pieces (E H : List Point) (c : Point → Nat) (k : Nat) : List Sheet :=
  (List.range k).map (piece E H c)

def Together (E H : List Point) (c : Point → Nat) :=
  ∀ p ∈ E, ∀ q ∈ H, close p q → c p=c q

def Apart (E : List Point) (c : Point → Nat) :=
  ∀ a ∈ E, ∀ p ∈ E, c a=c p → ∀ t : Nat, 0<t → ¬close a (p.1+10*t,p.2+10*t)

variable {E H : List Point} {c : Point → Nat} {i k n : Nat} {a p q : Point} {f : Field}

theorem part_mem : p ∈ part E c i ↔ p ∈ E ∧ c p=i := by
  simp [part]

theorem partition (nd : E.Nodup) (bound : ∀ p ∈ E, c p < k) :
    ((List.range k).flatMap (part E c)).Perm E := by
  have d : ((List.range k).flatMap (part E c)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun _ _ => nd.filter _
    refine List.Pairwise.imp ?_ List.nodup_range
    intro i j ne a ma p mp eq
    subst p
    exact ne ((part_mem.mp ma).2.symm.trans (part_mem.mp mp).2)
  apply (List.perm_ext_iff_of_nodup d nd).mpr
  intro x
  rw [List.mem_flatMap]
  exact ⟨fun ⟨_,_,m⟩ => (part_mem.mp m).1,fun m =>
    ⟨c x,List.mem_range.mpr (bound x m),part_mem.mpr ⟨m,rfl⟩⟩⟩

private theorem inj_map (nd : E.Nodup)
    (inj : ∀ a ∈ E, ∀ b ∈ E, Fold.phase a = Fold.phase b → a=b) :
    (E.map Fold.phase).Nodup := by
  induction E with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y,m,e⟩ := List.mem_map.mp h
      have eq := inj y (List.mem_cons_of_mem _ m) x List.mem_cons_self e
      exact a (eq ▸ m)
    exact ih b (fun u m v l => inj u (List.mem_cons_of_mem _ m) v (List.mem_cons_of_mem _ l))

theorem class_sound (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (same : Together (plus n f) (minus n f) c) (diff : Apart (plus n f) c) (i : Nat) :
    Sound (piece (plus n f) (minus n f) c i) := by
  let B := piece (plus n f) (minus n f) c i
  have apart : Fold.Apart n f (fun p => c p=i) :=
    fun a ma ca p mp cp => diff a ma p mp (ca.trans cp.symm)
  have inj : ∀ a ∈ B.add, ∀ b ∈ B.add, Fold.phase a = Fold.phase b → a=b := by
    intro a ma b mb e
    obtain ⟨u,v⟩ := part_mem.mp ma
    obtain ⟨x,y⟩ := part_mem.mp mb
    rcases Fold.phase_iff.mp e with h|h|h
    · exact h
    · exact False.elim (Fold.apart_unique apart a u v b x y h)
    exact False.elim (Fold.apart_unique apart b x y a u v h)
  refine ⟨inj_map ((extras_nodup _ _ _).filter _) inj,?_⟩
  intro p mp z near
  obtain ⟨m,t⟩ := part_mem.mp mp
  have reg := supp p (List.mem_append.mpr (.inl m))
  have bound (q : Point) (edge : close p q) : image B q.1 q.2 ≤ f q.1 q.2 := by
    simp only [image,Prod.eta]
    split
    · rename_i ins
      obtain ⟨a,l,e⟩ := List.mem_map.mp ins
      obtain ⟨u,v⟩ := part_mem.mp l
      exact Nat.le_of_eq (Fold.apart_absorbs apart p m t q edge ⟨a,u,v,e⟩).symm
    split
    · exact Nat.zero_le _
    rename_i no
    have loc : Fold.zone n q := by unfold Fold.zone;unfold NW at reg;unfold close at edge;omega
    have ref : reference n q.1 q.2 = template q.1 q.2 :=
      nw_reference ⟨loc.1.1,loc.2.1⟩ ⟨loc.1.2,loc.2.2⟩
    obtain ⟨x,y⟩ := cells_mem.mp (Fold.zone_mem loc)
    have cap : reference n q.1 q.2 ≤ 1 := bit (BandRepair.repaired_legal n hn) x y
    apply Nat.le_of_not_gt
    intro gt
    have hole : q ∈ minus n f := holes_mem.mpr ⟨x,y,by omega,by omega⟩
    exact no (List.mem_map.mpr ⟨q,part_mem.mpr ⟨hole,(same p m q hole edge).symm.trans t⟩,rfl⟩)
  unfold NW at reg
  unfold Fold.sees at near
  let u := fun a b => image B (z.1+a-1) (z.2+b-1)
  have le (a b : Nat) (x : a≤2) (y : b≤2) : u a b ≤ window f n z.1 z.2 a b := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    exact bound (z.1+a-1,z.2+b-1) (by simp only [close];omega)
  have cc : around u ≤ around (window f n z.1 z.2) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have centre := le 1 1 (by decide) (by decide)
  unfold window pad at centre
  rw [ite_eq_right (by omega)] at centre
  change u 1 1 ≤ f z.1 z.2 at centre
  have old := ok z.1 z.2 (by omega) (by omega)
  simp only [span,ite_eq_right (show z.1≠0 by omega),ite_eq_right (show z.2≠0 by omega),
    ite_eq_left (show z.1+1<n by omega),ite_eq_left (show z.2+1<n by omega)] at old
  change test 8 u
  unfold test
  omega

theorem colouring (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bound : ∀ p ∈ changeSet n f (reference n), c p < k)
    (same : Together (plus n f) (minus n f) c) (diff : Apart (plus n f) c) :
    Split (plus n f) (minus n f) (pieces (plus n f) (minus n f) c k) := by
  constructor
  · rw [pieces,List.flatMap_map]
    exact partition (extras_nodup _ _ _) (fun p m => bound p (List.mem_append.mpr (.inl m)))
  · rw [pieces,List.flatMap_map]
    exact partition (holes_nodup _ _ _) (fun p m => bound p (List.mem_append.mpr (.inr m)))
  intro b mb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mb
  exact class_sound hn ok supp same diff j

end GuardStrips.SquareHall.Layer.Wall
