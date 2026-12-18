import GuardStrips.CircuitCostFill
import GuardStrips.BulkMatching

/-! # Simultaneous pressure on every minimum completion

An affordable reversal on a tie at the critical size must be exact,
and its restored holes have to meet every free site's radius-two
neighbourhood. Thus every packing of free sites gives a lower bound
on the size of *any* such reversal, not just one chosen in advance.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings Frost
set_option maxHeartbeats 1400000

structure Move (n : Nat) (g : Field) (D F : Point → Prop) : Prop where
  ok : legal n (undo n g D F)
  restores : 0 < count (minus n g) F
  pays : count (plus n g) D ≤ count (minus n g) F

def Packed (xs : List Point) :=
  ∀ p ∈ xs, ∀ q ∈ xs, ∀ z, close p z → close q z → p=q

variable {n : Nat} {f g : Field} {p q : Point} {D F : Point → Prop}

private theorem undo_tally :
    (plus n (undo n g D F)).length + count (plus n g) D = (plus n g).length ∧
    (minus n (undo n g D F)).length + count (minus n g) F = (minus n g).length := by
  have l : (plus n (undo n g D F)).length = count (plus n g) (fun p => ¬D p) :=
    lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
      (fun _ => by rw [undo_plus,mem_select])
  have r : (minus n (undo n g D F)).length = count (minus n g) (fun p => ¬F p) :=
    lengths (holes_nodup _ _ _) (select_nodup (holes_nodup _ _ _) _)
      (fun _ => by rw [undo_minus,mem_select])
  have := count_complement (plus n g) D
  have := count_complement (minus n g) F
  omega

theorem Move.shorter (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length) (u : Move n g D F) :
    Tie n (undo n g D F) ∧ (minus n (undo n g D F)).length < (minus n f).length ∧
      count (plus n g) D = count (minus n g) F := by
  have e : Edit n (undo n g D F) := by
    refine ⟨u.ok,?_⟩
    intro x m
    apply t.support
    exact List.mem_append.mpr ((List.mem_append.mp m).imp
      (fun v => (undo_plus.mp v).1) (fun v => (undo_minus.mp v).1))
  have b := t.balance
  have r := u.restores
  have p := u.pays
  have l := undo_tally (n:=n) (g:=g) (D:=D) (F:=F)
  have v := size c
  have := substitution c e (by omega)
  exact ⟨⟨e,by omega⟩,by omega,by omega⟩

/-- One witness works for a whole set of simultaneously restored holes.
The centre is exactly saturated on the resulting tie unless it is p. -/
theorem Move.hits (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length) (u : Move n g D F) (h : Free n g p) :
    ∃ q ∈ minus n g, F q ∧ close p q ∧ ∃ z, sees z p ∧ sees z q ∧
      full n (fill (undo n g D F) p) z ∧ (z=p ∨ Tight n (undo n g D F) z) := by
  obtain ⟨r,lt,_⟩ := u.shorter c t k
  have a : undo n g D F p.1 p.2 = 0 := by
    have no : p ∉ minus n g := by rw [holes_mem]; simp [h.old]
    simp [undo,no,h.empty]
  obtain ⟨q,m,s,b⟩ := collision h r.toEdit a (blocked c r lt)
  have on := (extras_mem.mp m).2.2.1
  have off := (extras_mem.mp m).2.2.2
  unfold undo at on
  split at on
  · omega
  split at on
  · rename_i l
    exact ⟨q,l.1,l.2,s,b⟩
  omega

theorem Move.packing (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length) (u : Move n g D F)
    {xs : List Point} (nd : xs.Nodup) (far : Packed xs) (live : ∀ p ∈ xs, Free n g p) :
    xs.length ≤ count (minus n g) F := by
  classical
  have ex : ∀ p ∈ xs, ∃ q ∈ minus n g, F q ∧ close p q := by
    intro p m
    obtain ⟨q,b,a,s,_⟩ := u.hits c t k (live p m)
    exact ⟨q,b,a,s⟩
  let J := fun p => if h : p ∈ xs then Classical.choose (ex p h) else (0,0)
  have spec (p : Point) (m : p ∈ xs) : J p ∈ minus n g ∧ F (J p) ∧ close p (J p) := by
    simp only [J,dite_eq_left m]
    exact Classical.choose_spec (ex p m)
  rw [← count_true xs]
  apply inject_count nd J
  · exact fun p m _ => ⟨(spec p m).1,(spec p m).2.1⟩
  intro p m _ q l _ eq
  exact far p m q l (J q) (eq ▸ (spec p m).2.2) (spec q l).2.2

/-- A single hole reversible at cost at most one lies in the
intersection of *all* free-site neighbourhoods of the tie. -/
theorem Move.common (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length)
    (u : Move n g D (fun y => y=q)) : ∀ p, Free n g p → close p q := by
  intro p h
  obtain ⟨x,_,e,s,_⟩ := u.hits c t k h
  exact e ▸ s

/-- In particular this applies when just one of the original requests was
removed. Other simultaneous augmentations need not be known. -/
theorem coatom_hit (c : Canonical n f) (m : p ∈ plus n f)
    (u : Move n (drop n f p) D F) : ∃ q ∈ minus n f, F q ∧ close p q := by
  obtain ⟨q,b,a,s,_⟩ := u.hits c (drop_tie c m) (drop_del _ _ _) (drop_free c m)
  exact ⟨q,drop_minus.mp b,a,s⟩

end GuardStrips.SquareHall.RigidCut.Cost
