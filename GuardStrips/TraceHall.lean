import GuardStrips.TraceRate

/-! # A new unrestricted-size Hall criterion

Depth pairs in the same quadrant must nearly repeat modulo the
diagonal translation (10,10) for an active circuit to exist.
Only compare requests, never holes or the rest of the layout.
-/
namespace GuardStrips.SquareHall.RigidCut.TraceHall
open Rings Hall Wing Normal
set_option maxHeartbeats 1600000
variable {n : Nat} {f : Field} {Q : Point → Prop} {a p : Point}

def quadrant (n : Nat) (p : Point) := (high n p.1, high n p.2)

def clash (n : Nat) (a p : Point) : Prop :=
  quadrant n a = quadrant n p ∧ ∃ k : Nat, 0 < k ∧
    close (level n a.1, level n a.2) (level n p.1+10*k, level n p.2+10*k)

/-- The depth comparison is directional: a is deeper than p. -/
def separated (n : Nat) (f : Field) (Q : Point → Prop) : Prop :=
  ∀ a ∈ requests n f, Q a → ∀ p ∈ requests n f, Q p → ¬clash n a p

private theorem same_axis {x y : Nat} (h : 2*level n x + 54 ≤ n)
    (g : 2*level n y + 54 ≤ n) (l : x ≤ y+4) (r : y ≤ x+4) :
    high n x = high n y := by
  unfold level at h g
  simp only [high,decide_eq_decide]
  omega

theorem one_corner (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (ma : a ∈ requests n f) (ta : Q a) (mp : p ∈ requests n f) (tp : Q p) :
    quadrant n a = quadrant n p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,_,⟨v,mv,⟨_,he⟩,ev⟩,⟨w,mw,⟨_,ne⟩,ew⟩⟩ :=
    c.connected (fun t => quadrant n t = quadrant n p)
      (count_pos.mpr ⟨p,mp,tp,rfl⟩) (count_pos.mpr ⟨a,ma,ta,no⟩)
  have l := active_close ev
  have r := active_close ew
  unfold close at l r
  have u := (mem_select.mp mv).2
  have b := (mem_select.mp mw).2
  apply ne
  refine Eq.trans ?_ he
  exact Prod.ext (same_axis b.1.2 u.1.2 (by omega) (by omega))
    (same_axis b.2.2 u.2.2 (by omega) (by omega))

private theorem packed_sep (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (sep : separated n f Q) :
    TracePlant.Spaced (side n) (packed n (prune n f Q)) 1 := by
  intro u mu v mv k hk h
  obtain ⟨a,ha,rfl⟩ := Ledge.insert_source mu
  obtain ⟨p,hp,rfl⟩ := Ledge.insert_source mv
  obtain ⟨ma,ta⟩ := prune_plus.mp ha
  obtain ⟨mp,tp⟩ := prune_plus.mp hp
  have quad := one_corner c ma ta mp tp
  have ofst : offset n a = offset n p :=
    congrArg (fun z : Bool × Bool => start n z.1 z.2) quad
  have ac : a ∈ cells n := cells_mem.mpr ⟨(extras_mem.mp ha).1,(extras_mem.mp ha).2.1⟩
  have pc : p ∈ cells n := cells_mem.mpr ⟨(extras_mem.mp hp).1,(extras_mem.mp hp).2.1⟩
  apply sep a ma ta p mp tp
  refine ⟨quad,k,hk,?_⟩
  rw [pack_eq ac,pack_eq pc,ofst,Nat.one_mul] at h
  simp only [close] at h ⊢
  omega

theorem collision (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q) :
    ∃ a ∈ requests n f, Q a ∧ ∃ p ∈ requests n f, Q p ∧ clash n a p := by
  apply Classical.byContradiction
  intro no
  have sep : separated n f Q := fun a m t p v u h => no ⟨a,m,t,p,v,u,h⟩
  let g := prune n f Q
  have i : Interior n g := pruned_interior hn ok Q
  have bound := TracePlant.stable (by unfold side; omega)
    (packed_legal hn i) (packed_support hn i) (packed_sep c sep)
  have eq := packed_count hn i
  have ad : (plus n g).length = count (requests n f) Q :=
    TraceCut.tally (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _) (fun _ => prune_plus)
  have rm : (minus n g).length = count (minus n f) (near (requests n f) (Active n f) Q) :=
    TraceCut.tally (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => prune_minus)
  have bal : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance i.ok (BandRepair.repaired_legal n hn)
  have := c.balance
  omega

theorem cut (hn : 20≤n) (ok : legal n f) (sep : separated n f Q) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨_,sub,c⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  obtain ⟨a,m,t,p,v,u,h⟩ := collision hn ok c
  exact sep _ m (sub _ m t) _ v (sub _ v u) h

theorem matching (hn : 20≤n) (ok : legal n f) (sep : separated n f Q) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) 0) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (cut hn ok (Q:=fun p => Q p ∧ A p)
    (fun _ m t _ v u => sep _ m t.1 _ v u.1)) (count_mono ?_)
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

/-- Delete a vertex cover of the clashes. All other requests match. -/
theorem cover (hn : 20≤n) (ok : legal n f) (U : Point → Prop)
    (hit : ∀ a ∈ requests n f, ∀ p ∈ requests n f, clash n a p → U a ∨ U p) :
    defect (requests n f) (minus n f) (Active n f) ≤ count (requests n f) U := by
  apply defect_le_iff.mpr
  intro A
  have sep : separated n f (fun p => ¬U p ∧ A p) := by
    intro a m t p v u h
    exact (hit a m p v h).elim t.1 u.1
  have paid := cut hn ok sep
  have mono : count (minus n f) (near (requests n f) (Active n f) (fun p => ¬U p ∧ A p)) ≤
      count (minus n f) (near (requests n f) (Active n f) A) := by
    apply count_mono
    rintro q _ ⟨p,m,t,r⟩
    exact ⟨p,m,t.2,r⟩
  have rem : count (requests n f) (fun p => U p ∧ A p) ≤ count (requests n f) U :=
    count_mono (fun _ _ t => t.1)
  rw [← count_split (requests n f) U A,count_select (requests n f) U A,
    count_select (requests n f) (fun x => ¬U x) A]
  omega

theorem jump (h : clash n a p) :
    level n p.1+8 ≤ level n a.1 ∧ level n p.2+8 ≤ level n a.2 ∧
    level n a.1 + level n p.2 ≤ level n p.1 + level n a.2 + 4 ∧
    level n a.2 + level n p.1 ≤ level n p.2 + level n a.1 + 4 := by
  obtain ⟨_,k,hk,g⟩ := h
  simp only [close] at g
  omega

/-- Each of the four quadrants can choose a different strip, or more
generally any set admitting no simultaneous increase of eight. -/
theorem strip (hn : 20≤n) (ok : legal n f)
    (width : ∀ a ∈ requests n f, Q a → ∀ p ∈ requests n f, Q p →
      quadrant n a = quadrant n p →
      level n a.1 ≤ level n p.1+7 ∨ level n a.2 ≤ level n p.2+7) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) 0) := by
  apply matching hn ok
  intro a m t p v u h
  have := width a m t p v u h.1
  have := jump h
  omega

theorem finite (hn : 20≤n) (hi : n≤93) (ok : legal n f) :
    Condition (requests n f) (minus n f) close 0 := by
  intro S
  have sep : separated n f S := by
    intro a m _ p v _ h
    have := (mem_select.mp m).2.1.2
    have := (mem_select.mp v).2.1.1
    have := (jump h).1
    omega
  rw [Nat.add_zero]
  refine Nat.le_trans (cut hn ok sep) (count_mono ?_)
  rintro q _ ⟨a,m,t,e⟩
  exact ⟨a,m,t,active_close e⟩

end GuardStrips.SquareHall.RigidCut.TraceHall
