import GuardStrips.CircuitCost
import GuardStrips.FrostTight

/-! # Free additions and the geometry of shorter completions

Any site one can insert into a tie of critical size gives another
canonical board. On a shorter tie this is impossible, so unless the
site is already occupied there must be a new blocker. The certificate
here includes the actual centre and its tightness off the inserted site.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings Frost
set_option maxHeartbeats 1400000

def fill (g : Field) (p : Point) : Field := fun x y => if (x,y)=p then 1 else g x y

structure Blank (n : Nat) (g : Field) (p : Point) : Prop where
  place : NW n p
  old : reference n p.1 p.2 = 0
  empty : g p.1 p.2 = 0

structure Free (n : Nat) (g : Field) (p : Point) : Prop extends Blank n g p where
  legal : Rings.legal n (fill g p)

structure Tie (n : Nat) (g : Field) : Prop extends Edit n g where
  balance : (plus n g).length = (minus n g).length

variable {n : Nat} {f g r : Field} {p q z : Point}

theorem Blank.cell (h : Blank n g p) : p ∈ cells n := by
  have a := h.place
  unfold NW at a
  rw [cells_mem]
  omega

theorem Blank.raise (h : Blank n g p) : Raises n g (fill g p) p := by
  intro x _
  simp only [fill,Prod.eta]
  split
  · subst x
    rw [h.empty]
  simp

theorem Blank.add (h : Blank n g p) :
    q ∈ plus n (fill g p) ↔ q = p ∨ q ∈ plus n g := by
  rw [extras_mem,extras_mem]
  simp only [fill,Prod.eta]
  by_cases eq : q=p
  · subst q
    have a := cells_mem.mp h.cell
    simp [h.old,a.1,a.2]
  simp [eq]

theorem Blank.del (h : Blank n g p) :
    q ∈ minus n (fill g p) ↔ q ∈ minus n g := by
  rw [holes_mem,holes_mem]
  simp only [fill,Prod.eta]
  split
  · subst q
    simp [h.old]
  rfl

theorem Blank.sizes (h : Blank n g p) :
    (plus n (fill g p)).length = (plus n g).length + 1 ∧
    (minus n (fill g p)).length = (minus n g).length := by
  have a : (p :: plus n g).Nodup := List.nodup_cons.mpr
    ⟨by rw [extras_mem]; simp [h.empty],extras_nodup _ _ _⟩
  refine ⟨lengths (extras_nodup _ _ _) a (fun q => h.add.trans List.mem_cons.symm),
    lengths (holes_nodup _ _ _) (holes_nodup _ _ _) (fun q => h.del)⟩

theorem Free.extended (h : Free n g p) (e : Edit n g) : Edit n (fill g p) := by
  refine ⟨h.legal,?_⟩
  intro q mq
  rcases List.mem_append.mp mq with a|a
  · rcases h.add.mp a with rfl|b
    · exact h.place
    exact e.support q (List.mem_append.mpr (.inl b))
  exact e.support q (List.mem_append.mpr (.inr (h.del.mp a)))

theorem Free.win (h : Free n g p) (t : Tie n g) (large : 20 ≤ n) : Win n (fill g p) := by
  refine ⟨h.legal,(h.extended t.toEdit).support,?_⟩
  have b : total n (fill g p) + (minus n (fill g p)).length =
      total n (reference n) + (plus n (fill g p)).length :=
    balance h.legal (BandRepair.repaired_legal n large)
  have := h.sizes
  have := t.balance
  omega

theorem Free.canonical (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length) (h : Free n g p) :
    Canonical n (fill g p) := by
  apply transfer c (h.win t c.large)
  rw [h.sizes.1,t.balance,k,size c]
  exact Nat.le_refl _

theorem drop_tie (c : Canonical n f) (m : p ∈ plus n f) : Tie n (drop n f p) := by
  refine ⟨dropped c p,?_⟩
  rw [drop_del]
  have := size c
  have := drop_add m
  omega

theorem drop_free (c : Canonical n f) (m : p ∈ plus n f) : Free n (drop n f p) p := by
  have eq : fill (drop n f p) p = f := by
    funext x y
    by_cases h : (x,y)=p
    · subst p
      simpa only [fill,ite_true] using (extras_mem.mp m).2.2.1.symm
    simp [fill,h,drop,undo]
  refine ⟨⟨c.support p (List.mem_append.mpr (.inl m)),(extras_mem.mp m).2.2.2,?_⟩,
    eq.symm ▸ c.ok⟩
  simp [drop,undo,m]

/-- A tie using strictly fewer holes cannot admit any fresh addition. -/
theorem blocked (c : Canonical n f) (t : Tie n r)
    (short : (minus n r).length < (minus n f).length) : ¬ Free n r p := by
  intro h
  have := (lower c (h.win t c.large)).2
  rw [h.sizes.2] at this
  exact Nat.not_le.mpr short this

/-- A vacancy that is no longer free has a full witness. -/
theorem barrier (t : Edit n r) (b : Blank n r p) (no : ¬ Free n r p) :
    ∃ z, full n (fill r p) z ∧ sees z p ∧ (z=p ∨ Tight n r z) := by
  have bad : ¬ legal n (fill r p) := fun ok => no ⟨b,ok⟩
  have bits : ∀ v ∈ cells n, fill r p v.1 v.2 ≤ 1 := by
    intro v mv
    have := bit t.ok (cells_mem.mp mv).1 (cells_mem.mp mv).2
    unfold fill
    split <;> omega
  unfold legal at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨x,y,l,u,d⟩ := bad
  let z : Point := (x,y)
  have m : z ∈ cells n := cells_mem.mpr ⟨l,u⟩
  have h := bits z m
  have v : full n (fill r p) z := by
    simp only [z] at h
    exact ⟨m,by simp only [z]; omega,by simp only [z]; omega⟩
  obtain ⟨a,ma,s,up,dn,_⟩ := witness t.ok bits v
  have eq : a=p := by
    have e := b.raise a ma
    split at e
    · assumption
    omega
  subst a
  refine ⟨z,v,s,b.raise.tight b.cell s ?_ v⟩
  rintro ⟨_,one,too⟩
  rcases t.ok _ _ l u with k|⟨_,k⟩ <;> simp only [z] at one too <;> omega

/-- A site legal on one board but blocked on another sees a new
occupant from the latter through an actual obstruction. -/
theorem collision (h : Free n g p) (t : Edit n r) (empty : r p.1 p.2 = 0)
    (no : ¬ Free n r p) :
    ∃ q ∈ extras n r g, close p q ∧ ∃ z, sees z p ∧ sees z q ∧
      full n (fill r p) z ∧ (z=p ∨ Tight n r z) := by
  obtain ⟨z,v,s,a⟩ := barrier t ⟨h.place,h.old,empty⟩ no
  have bits : ∀ v ∈ cells n, fill r p v.1 v.2 ≤ 1 := by
    intro x mx
    have := bit t.ok (cells_mem.mp mx).1 (cells_mem.mp mx).2
    unfold fill
    split <;> omega
  obtain ⟨q,m,u,on,off,_⟩ := witness h.legal bits v
  simp only [fill,Prod.eta] at on off
  split at off
  · omega
  rename_i ne
  rw [ite_eq_right ne] at on
  obtain ⟨x,y⟩ := cells_mem.mp m
  refine ⟨q,extras_mem.mpr ⟨x,y,on,off⟩,?_,z,s,u,v,a⟩
  unfold close
  unfold sees at s u
  omega

end GuardStrips.SquareHall.RigidCut.Cost
