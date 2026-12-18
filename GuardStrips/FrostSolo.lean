import GuardStrips.FrostTight

/-! # Restoring one actual hole, without any auxiliary exemptions

A non-heavy hole has incompatible blocking windows. Each request
misses at least one obstruction to restoration, and every obstruction
sees some request. In particular there are at least two distinct
blocking centres for such a hole. -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Rings Wing
set_option maxHeartbeats 1600000
variable {n : Nat} {f : Field} {p q z : Point}

noncomputable def solo (n : Nat) (f : Field) (q : Point) :=
  undo n f (fun _ => False) (fun y => y=q)

def Heavy (n : Nat) (f : Field) (q : Point) :=
  capacity n q + 2 ≤ around (window f n q.1 q.2)

def Blocker (n : Nat) (f : Field) (q z : Point) :=
  full n (solo n f q) z ∧ sees z q ∧ (z=q ∨ Tight n f z) ∧
    ∃ r ∈ requests n f, sees z r ∧ Active n f r q

theorem restore (m : q ∈ minus n f) : Raises n f (solo n f q) q := by
  intro y _
  by_cases e : y=q
  · subst y
    have a : f q.1 q.2 = 0 := (holes_mem.mp m).2.2.2
    rcases q with ⟨i,j⟩
    simp [solo,undo,a,m]
  rcases y with ⟨i,j⟩
  unfold solo undo
  grind

theorem reinsert (m : p ∈ plus n f) :
    Raises n (undo n f (fun x => x=p) (fun y => y=q)) (solo n f q) p := by
  intro x _
  by_cases e : x=p
  · subst x
    have a : f p.1 p.2 = 1 := (extras_mem.mp m).2.2.1
    rcases p with ⟨i,j⟩
    simp [solo,undo,a,m]
  rcases x with ⟨i,j⟩
  unfold solo undo
  grind

theorem blocker (c : Canonical n f) (m : q ∈ minus n f) (v : full n (solo n f q) z) :
    Blocker n f q z := by
  obtain ⟨r,k,y,_,_,e,t,u,s⟩ := influence c.large c.ok v
  change y=q at e
  subst y
  have b : ¬full n f z := by
    rintro ⟨w,d,l⟩
    obtain ⟨x,y⟩ := cells_mem.mp w
    rcases c.ok _ _ x y with a|⟨_,a⟩ <;> omega
  have mq : q ∈ cells n := change_mem (List.mem_append.mpr (.inr m))
  exact ⟨v,s,(restore m).tight mq s b v,r,c.regular_all.symm ▸ k,u,t⟩

/-- If the hole itself is not heavy, deleting any chosen addition
still leaves an actual one-hole blocker outside its window. -/
theorem miss (c : Canonical n f) (m : q ∈ minus n f) (light : ¬Heavy n f q)
    (mp : p ∈ requests n f) : ∃ z, Blocker n f q z ∧ ¬sees z p := by
  rw [c.regular_all] at mp
  let g := undo n f (fun x => x=p) (fun y => y=q)
  have bad : ¬legal n g := by
    intro ok
    have pos : 0 < count (minus n f) (fun y => y=q) := count_pos.mpr ⟨q,m,rfl⟩
    have k := c.strict (D:=fun x => x=p) (F:=fun y => y=q) ok pos
    have l : count (plus n f) (fun x => x=p) ≤ 1 :=
      singleton_le (extras_nodup _ _ _) p
    omega
  obtain ⟨z,v⟩ := failure c.ok bad
  have up : Raises n g (solo n f q) p := reinsert mp
  have u : full n (solo n f q) z := by
    apply full_of_le v (undo_bits c.ok z v.1)
    intro x hx _
    change g x.1 x.2 ≤ solo n f q x.1 x.2
    rw [up _ hx]
    omega
  have t := blocker c m u
  refine ⟨z,t,?_⟩
  intro s
  have x : p ∈ cells n := change_mem (List.mem_append.mpr (.inl mp))
  have r := up.rim x s
  have d : z≠p := by
    intro e
    have a := up _ v.1
    rw [ite_eq_left e] at a
    have k := v.2.1
    change g z.1 z.2 = 1 at k
    have b := u.2.1
    omega
  rw [ite_eq_right (Ne.symm d)] at r
  have a : capacity n z + 2 ≤ around (window (solo n f q) n z.1 z.2) := by
    have b : span n z.1 * span n z.2 - 1 < 2 * around (window g n z.1 z.2) := v.2.2
    unfold capacity
    omega
  have mq : q ∈ cells n := change_mem (List.mem_append.mpr (.inr m))
  have h := (restore m).rim mq t.2.1
  rcases t.2.2.1 with e|e
  · subst z
    rw [ite_eq_left rfl] at h
    unfold Heavy at light
    omega
  have b := e.2.2
  split at h <;> omega

theorem incompatible (c : Canonical n f) (m : q ∈ minus n f) :
    Heavy n f q ∨
    ((∀ p ∈ requests n f, ∃ z, Blocker n f q z ∧ ¬sees z p) ∧
      ∃ z w, Blocker n f q z ∧ Blocker n f q w ∧ z ≠ w) := by
  by_cases a : Heavy n f q
  · exact .inl a
  refine .inr ⟨fun _ => miss c m a,?_⟩
  obtain ⟨_,mp,_⟩ := c.cover m
  obtain ⟨z,v,_⟩ := miss c m a mp
  obtain ⟨r,mr,s,_⟩ := v.2.2.2
  obtain ⟨w,t,d⟩ := miss c m a mr
  exact ⟨z,w,v,t,fun e => d (e ▸ s)⟩

end GuardStrips.SquareHall.RigidCut.Frost
