import GuardStrips.Frost
import GuardStrips.ForkPath

/-! # Two competing restorations

A side keeps its own additions. Restore every private hole not touched
by that side, and then the chosen subset T of the shared holes. Atoms
are minimal sets causing actual overfill at a single, specified centre. -/
namespace GuardStrips.SquareHall.RigidCut.ForkLocal
open Hall Rings Frost Fork
set_option maxHeartbeats 1000000

structure Cut (n : Nat) (f : Field) where
  ok : legal n f
  R : Point → Point → Prop
  safe : Safe n f R
  side : Point → Bool
  both : ∀ i, ∃ p ∈ plus n f, side p = i

variable {n : Nat} {f : Field} (a : Cut n f) {i : Bool} {T : Point → Prop} {z q : Point}

def hits (i : Bool) := near (plus n f) a.R (fun p => a.side p = i)
def pool (q : Point) := q ∈ minus n f ∧ hits a true q ∧ hits a false q
def restore (i : Bool) (T : Point → Prop) (q : Point) := ¬hits a i q ∨ T q
noncomputable def board (i : Bool) (T : Point → Prop) :=
  undo n f (fun p => a.side p ≠ i) (restore a i T)

theorem base (i : Bool) : legal n (board a i (fun _ => False)) := by
  apply a.safe
  rintro p hp r _ h (no|no) e
  · exact no ⟨p,hp,Classical.not_not.mp h,e⟩
  exact no

theorem increase {U : Point → Prop} (sub : ∀ p ∈ cells n, sees z p → T p → U p)
    (bad : full n (board a i T) z) : full n (board a i U) z := by
  have mono (p : Point) (m : p ∈ cells n) (s : sees z p) :
      board a i T p.1 p.2 ≤ board a i U p.1 p.2 := by
    have h : restore a i T p → restore a i U p := Or.imp_right (sub p m s)
    unfold board undo

    split
    · omega
    split
    · rename_i e
      rw [ite_eq_left (And.intro e.1 (h e.2))]
      exact Nat.le_refl _
    split <;> try omega
    exact bit (a.ok) (cells_mem.mp m).1 (cells_mem.mp m).2
  have u := around_le mono
  obtain ⟨m,o,w⟩ := bad
  have := mono z m (by unfold sees;omega)
  have := undo_bits (D:=fun p => a.side p ≠ i) (F:=restore a i U) a.ok z m
  change board a i U z.1 z.2 ≤ 1 at this
  exact ⟨m,by omega,by omega⟩

theorem impossible (v : legal n f) (h : full n f z) : False := by
  obtain ⟨m,b,l⟩ := h
  have := v _ _ (cells_mem.mp m).1 (cells_mem.mp m).2
  rcases this with u|⟨_,u⟩ <;> omega

structure Atom (i : Bool) (z : Point) (T : Point → Prop) : Prop where
  shared : ∀ q, T q → pool a q
  crowd : full n (board a i T) z
  minimal : ∀ q, T q → ¬full n (board a i (fun r => r≠q ∧ T r)) z

theorem visible (h : Atom a i z T) (m : T q) : sees z q := by
  apply Classical.byContradiction
  intro no
  exact h.minimal q m (increase a (fun p _ s t => ⟨fun e => no (e ▸ s),t⟩) h.crowd)

theorem occupied (h : Atom a i z T) : ∃ q, T q := by
  apply Classical.byContradiction
  intro no
  exact impossible (base a i) (increase a (fun p _ _ t => no ⟨p,t⟩) h.crowd)

theorem atom_of_bad (sub : ∀ q, T q → pool a q) (bad : full n (board a i T) z) :
    ∃ U, Atom a i z U ∧ ∀ q, U q → T q := by
  generalize e : count (minus n f) T = k
  induction k using Nat.strongRecOn generalizing T with
  | ind k ih =>
    by_cases d : ∃ q, T q ∧ full n (board a i (fun r => r≠q ∧ T r)) z
    · obtain ⟨q,u,v⟩ := d
      have s := count_split (minus n f) (fun p => p=q) T
      rw [count_select,count_select] at s
      have w : 0 < count (minus n f) (fun r => r=q ∧ T r) :=
        count_pos.mpr ⟨q,(sub q u).1,rfl,u⟩
      have l : count (minus n f) (fun r => ¬r=q ∧ T r) < k := by omega
      obtain ⟨U,b,c⟩ := ih _ l (fun r t => sub r t.2) v rfl
      exact ⟨U,b,fun r t => (c r t).2⟩
    exact ⟨T,⟨sub,bad,fun q m h => d ⟨q,m,h⟩⟩,fun _ t => t⟩

def part (g : Point → Bool) (i : Bool) (q : Point) := pool a q ∧ g q = i

/-- Any two independent legal releases leave at least one unit unpaid,
even counting doubly released holes twice. -/
theorem deficit (c : Canonical n f) (U : Bool → Point → Prop)
    (sub : ∀ i q, U i q → pool a q) (v : ∀ i, legal n (board a i (U i))) :
    count (minus n f) (U true) + count (minus n f) (U false) < count (minus n f) (pool a) := by
  have strict (j : Bool) : count (minus n f) (restore a j (U j)) <
      count (plus n f) (fun p => a.side p ≠ j) := by
    obtain ⟨x,m,e⟩ := a.both (!j)
    have pos : 0 < count (plus n f) (fun p => a.side p ≠ j) :=
      count_pos.mpr ⟨x,m,by rw [e];cases j <;> decide⟩
    have k := c.exchange (F:=restore a j (U j)) (D:=fun p => a.side p ≠ j) (v j) (by omega)
    have := c.gain
    omega
  have aux (l : List Point) (s : l ⊆ minus n f) :
      l.length + count l (U true) + count l (U false) ≤
        count l (restore a true (U true)) + count l (restore a false (U false)) + count l (pool a) := by
    classical
    induction l with
    | nil => simp
    | cons x l ih =>
      have h := ih (fun _ m => s (List.mem_cons_of_mem _ m))
      have m : x ∈ minus n f := s (by simp)
      have t := sub true x
      have b := sub false x
      simp only [List.length_cons,count_cons,restore,pool] at *
      by_cases p : hits a true x <;> by_cases q : hits a false x <;>
        simp [m,p,q] at t b ⊢ <;> simp_all only [ite_false] <;> omega
  have e := count_complement (plus n f) (fun p => a.side p ≠ true)
  have eq : (fun p => ¬a.side p ≠ true) = (fun p => a.side p ≠ false) := by
    funext p; cases a.side p <;> simp
  rw [eq] at e
  have u := strict true
  have w := strict false
  have b : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have := c.one
  have := aux _ (fun _ t => t)
  omega

theorem block (c : Canonical n f) (g : Point → Bool) :
    ∃ i z T, Atom a i z T ∧ ∀ q, T q → g q = i := by
  by_cases d : ∃ i, ¬legal n (board a i (part a g i))
  · obtain ⟨i,h⟩ := d
    obtain ⟨z,w⟩ := failure a.ok h
    obtain ⟨T,b,v⟩ := atom_of_bad a (T:=part a g i) (fun _ m => m.1) w
    exact ⟨i,z,T,b,fun q m => (v q m).2⟩
  have l := deficit a c (part a g) (fun _ _ m => m.1)
    (fun i => Classical.byContradiction (fun h => d ⟨i,h⟩))
  have u := count_split (minus n f) (fun p => g p = true) (pool a)
  rw [count_select,count_select] at u
  unfold part at l
  have e : (fun p => g p = true ∧ pool a p) = (fun p => pool a p ∧ g p = true) :=
    funext (fun _ => propext and_comm)
  have k : (fun p => ¬g p = true ∧ pool a p) = (fun p => pool a p ∧ g p = false) := by
    funext p; cases g p <;> simp
  rw [e,k] at u
  omega

end GuardStrips.SquareHall.RigidCut.ForkLocal
