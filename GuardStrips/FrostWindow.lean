import GuardStrips.Frost

/-! # Two-sided exemptions inside an overfull window

Choose independently at each centre a set of free requests and a
set of free holes. Legality need only be checked at that one centre,
separately after allowing the free requests on the reference and
after allowing the free holes on the edited board. The retained
rectangle of incidences suffices. No consistency is required between
the choices at overlapping windows. -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Rings Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {D F E H : Point → Prop} {p q z : Point}
  {R : Point → Point → Prop}

open Classical in
noncomputable def allow (a b : Field) (E : Point → Prop) : Field :=
  fun x y => if E (x,y) then max (a x y) (b x y) else a x y

/-- A rectangle of surviving incidences at each overfull centre. -/
def Blocks (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  ∀ z, full n (unionBoard n f) z → ∃ E H : Point → Prop,
    ¬full n (allow (reference n) f E) z ∧ ¬full n (allow f (reference n) H) z ∧
    ∀ p ∈ plus n f, ∀ q ∈ minus n f, sees z p → sees z q → ¬E p → ¬H q → R p q

theorem full_of_le {a b : Field} (v : full n a z) (cap : b z.1 z.2 ≤ 1)
    (dom : ∀ p ∈ cells n, sees z p → a p.1 p.2 ≤ b p.1 p.2) : full n b z := by
  have s := dom z v.1 (by unfold sees;omega)
  have h := around_le dom
  obtain ⟨m,e,l⟩ := v
  exact ⟨m,by omega,by omega⟩

theorem full_union (hn : 20≤n) (ok : legal n f) (v : full n (undo n f D F) z) :
    full n (unionBoard n f) z := by
  apply full_of_le v
  · obtain ⟨x,y⟩ := cells_mem.mp v.1
    have a := bit ok x y
    have b : reference n z.1 z.2 ≤ 1 := bit (BandRepair.repaired_legal n hn) x y
    unfold unionBoard
    omega
  intro p _ _
  unfold undo unionBoard
  split
  · omega
  split
  · rename_i t
    have e : reference n p.1 p.2 = 1 := (holes_mem.mp t.1).2.2.1
    omega
  omega

theorem full_left (hn : 20≤n) (ok : legal n f) (v : full n (undo n f D F) z)
    (free : ∀ p ∈ plus n f, sees z p → ¬D p → E p) :
    full n (allow (reference n) f E) z := by
  apply full_of_le v
  · obtain ⟨x,y⟩ := cells_mem.mp v.1
    have a := bit ok x y
    have b : reference n z.1 z.2 ≤ 1 := bit (BandRepair.repaired_legal n hn) x y
    unfold allow
    split <;> omega
  intro p m s
  apply Nat.le_of_not_gt
  intro lt
  have u := undo_bits (D:=D) (F:=F) ok p m
  have w : reference n p.1 p.2 = 0 := by
    unfold allow at lt
    split at lt <;> omega
  have h := undo_plus (n:=n) (f:=f) (p:=p) (D:=D) (F:=F) |>.mp
    (extras_mem.mpr ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,by omega,w⟩)
  have k := free p h.1 s h.2
  have i : f p.1 p.2 = 1 := (extras_mem.mp h.1).2.2.1
  unfold allow at lt
  rw [ite_eq_left k] at lt
  omega

theorem full_right (hn : 20≤n) (ok : legal n f) (v : full n (undo n f D F) z)
    (free : ∀ q ∈ minus n f, sees z q → F q → H q) :
    full n (allow f (reference n) H) z := by
  apply full_of_le v
  · obtain ⟨x,y⟩ := cells_mem.mp v.1
    have a := bit ok x y
    have b : reference n z.1 z.2 ≤ 1 := bit (BandRepair.repaired_legal n hn) x y
    unfold allow
    split <;> omega
  intro q _ s
  unfold undo
  split
  · omega
  split
  · rename_i t
    have e : reference n q.1 q.2 = 1 := (holes_mem.mp t.1).2.2.1
    unfold allow
    rw [ite_eq_left (free q t.1 s t.2)]
    omega
  unfold allow
  split <;> omega

theorem Blocks.safe (h : Blocks n f R) (hn : 20≤n) (ok : legal n f) : Safe n f R := by
  intro D F off
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,v⟩ := failure ok bad
  obtain ⟨E,H,l,r,b⟩ := h z (full_union hn ok v)
  apply l
  apply full_left hn ok v
  intro p hp s d
  apply Classical.byContradiction
  intro ne
  apply r
  apply full_right hn ok v
  intro q hq t u
  apply Classical.byContradiction
  exact fun nm => off p hp q hq d u (b p hp q hq s t ne nm)

/-- Active is recovered by exempting all noncentral positions on
a side whenever its centre is vacant. -/
theorem active_blocks (hn : 20≤n) (ok : legal n f) : Blocks n f (Active n f) := by
  intro z v
  let empty := fun (a : Field) (p : Point) => a z.1 z.2 ≠ 1 ∧ z ≠ p
  have free (a b : Field) (o : legal n a) : ¬full n (allow a b (empty a)) z := by
    rintro ⟨m,e,l⟩
    have az : a z.1 z.2 = 1 := by simpa [allow,empty] using e
    have eq : allow a b (empty a) = a := by
      funext i j
      simp [allow,empty,az]
    rw [eq] at l
    obtain ⟨x,y⟩ := cells_mem.mp m
    rcases o _ _ x y with w|⟨_,w⟩ <;> omega
  refine ⟨empty (reference n),empty f,free _ _ (BandRepair.repaired_legal n hn),
    free _ _ ok,?_⟩
  intro p _ q _ s t a b
  unfold empty at a b
  exact ⟨z,v,s,t,by grind,by grind⟩

end GuardStrips.SquareHall.RigidCut.Frost
