import GuardStrips.RigidCutSmall

/-! # Crowding persists in the original graph
Every exceptional request of every minimal active Hall obstruction
has four actual active-neighbour holes in its own radius-six box. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Normal Probe
set_option maxHeartbeats 1800000
variable {n : Nat} {f : Field} {Q : Point → Prop} {p q r : Point}

abbrev Neighbours (n : Nat) (f : Field) (Q : Point → Prop) :=
  near (requests n f) (Active n f) Q

theorem third (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p)
    (mq : q ∈ minus n f) (aq : Neighbours n f Q q)
    (mr : r ∈ minus n f) (ar : Neighbours n f Q r) (d : q≠r) (y : Point) :
    ∃ z ∈ requests n f, Q z ∧ z≠p ∧ z≠y ∧ (Active n f z q ∨ Active n f z r) := by
  let U := fun x => x=p ∨ x=y
  let A := fun x => ¬U x ∧ Q x
  have l : count (requests n f) A ≤ count (minus n f) (Neighbours n f A) :=
    c.below A (fun _ _ h => h.2) ⟨p,mp,qp,fun h => h.1 (.inl rfl)⟩
  have b := c.balance
  change count (requests n f) Q = count (minus n f) (Neighbours n f Q)+1 at b
  have s := count_split (requests n f) U Q
  rw [count_select (requests n f) (fun x => ¬U x)] at s
  change count (select (requests n f) U) Q + count (requests n f) A = _ at s
  have k : count (requests n f) U ≤ 2 := by
    have sub : select (requests n f) U ⊆ [p,y] := by
      intro z m
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      exact (mem_select.mp m).2
    exact (select_nodup c.nodup _).length_le_of_subset sub
  have u : count (select (requests n f) U) Q ≤ count (requests n f) U := count_le _ _
  apply Classical.byContradiction
  intro no
  have j : count (minus n f) (Neighbours n f A) + 2 ≤
      count (minus n f) (Neighbours n f Q) := by
    rw [← count_split (minus n f) (Neighbours n f A) (Neighbours n f Q),
      count_select,count_select]
    apply Nat.add_le_add
    · apply count_mono
      rintro t _ ⟨x,m,h,e⟩
      exact ⟨⟨x,m,h,e⟩,x,m,h.2,e⟩
    · have sub : [q,r] ⊆ select (minus n f)
          (fun t => ¬Neighbours n f A t ∧ Neighbours n f Q t) := by
        intro t mt
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mt
        apply mem_select.mpr
        refine ⟨by rcases mt with h|h <;> subst t <;> assumption,?_,
          by rcases mt with h|h <;> subst t <;> assumption⟩
        rintro ⟨x,m,⟨h,tq⟩,e⟩
        exact no ⟨x,m,tq,fun a => h (.inl a),fun a => h (.inr a),
          by rcases mt with a|a <;> subst t <;> simp [e]⟩
      exact (show [q,r].Nodup by simp [d]).length_le_of_subset sub
  omega

theorem to_pack (hn : 20≤n) (g : Interior n f) (m : p ∈ plus n f) :
    pack n p ∈ plus (side n) (packed n f) := by
  have h : p ∈ changeSet n f (reference n) := List.mem_append.mpr (.inl m)
  have mem := change_mem h
  have eq := pack_agrees mem (g.support p h)
  have src := plant_image (b:=reference (side n)) g.ok
    (BandRepair.repaired_legal n hn) (pack_inj hn) mem eq
  have bound := cells_mem.mp (pack_mem mem)
  obtain ⟨_,_,one,zero⟩ := extras_mem.mp m
  exact extras_mem.mpr ⟨bound.1,bound.2,src.trans one,eq.trans zero⟩

theorem image_marked (m : p ∈ cells n) (a : Bridge.marked n p) :
    Bridge.marked (side n) (pack n p) := by
  have h := pack_NW m
  unfold NW at h
  unfold Bridge.marked at *
  rw [phase_eq (pack_mem m)]
  have x : level (side n) (pack n p).1 = (pack n p).1 := by unfold level;omega
  have y : level (side n) (pack n p).2 = (pack n p).2 := by unfold level;omega
  have t : origin (side n) (high (side n) (pack n p).1) (high (side n) (pack n p).2) = 0 := by
    simp [origin,high,show ¬side n ≤ 2*(pack n p).1 by omega,show ¬side n ≤ 2*(pack n p).2 by omega]
  rw [delta,x,y,t,Nat.add_zero]
  rw [delta_eq m] at a
  exact a

theorem tag (hn : 20 ≤ n) (i j : Nat) (e s d t : Bool)
    (l : level n i + start n e s ≤ level n j + start n d t+6)
    (r : level n j + start n d t ≤ level n i + start n e s+6) : e = d ∧ s = t := by
  have a : level n i ≤ n := by unfold level; omega
  have b : level n j ≤ n := by unfold level; omega
  have c : origin n e s ≤ 5 := by unfold origin; split <;> omega
  have f : origin n d t ≤ 5 := by unfold origin; split <;> omega
  unfold start at l r
  cases e <;> cases s <;> cases d <;> cases t <;>
    simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> first | simp | omega
  all_goals omega

theorem reflect_six (hn : 20≤n) (m : p ∈ cells n) (a : q ∈ cells n)
    (h : within (pack n p) (pack n q) 6) : within p q 6 := by
  rw [pack_eq m,pack_eq a] at h
  simp only [within,offset] at h
  obtain ⟨e,s⟩ := tag hn _ _ _ _ _ _ h.1 h.2.1
  rw [e,s] at h
  simp only [high,decide_eq_decide] at e s
  rw [cells_mem] at m a
  unfold within
  unfold level at h
  omega

private theorem packed_rich (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p)
    (hq : q ∈ minus (side n) (packed n (prune n f Q)))
    (hr : r ∈ minus (side n) (packed n (prune n f Q)))
    (d : q ≠ r) (l : close (pack n p) q) (u : close (pack n p) r) :
    Probe.Supported.Rich (side n) (packed n (prune n f Q)) (pack n p) := by
  obtain ⟨x,hx,rfl⟩ := Ledge.remove_source hq
  obtain ⟨y,hy,rfl⟩ := Ledge.remove_source hr
  obtain ⟨mx,ax⟩ := prune_minus.mp hx
  obtain ⟨my,ay⟩ := prune_minus.mp hy
  have e : x≠y := fun g => d (congrArg _ g)
  have mv (v : Point) (h : v ∈ requests n f) : v ∈ cells n :=
    change_mem (List.mem_append.mpr (.inl (mem_select.mp h).1))
  have xmem : x ∈ cells n := change_mem (List.mem_append.mpr (.inr mx))
  have ymem : y ∈ cells n := change_mem (List.mem_append.mpr (.inr my))
  have extra (v : Point) : ∃ z, pack n z ∈ plus (side n) (packed n (prune n f Q)) ∧
      pack n z ≠ pack n p ∧ pack n z ≠ pack n v ∧ within (pack n p) (pack n z) 4 := by
    obtain ⟨z,mz,a,b,t,j⟩ := third c mp qp mx ax my ay e v
    refine ⟨z,to_pack hn (pruned_interior hn ok Q) (prune_plus.mpr ⟨mz,a⟩),
      fun g => b (pack_inj hn _ _ g),fun g => t (pack_inj hn _ _ g),?_⟩
    rcases j with h|h
    · have g := pack_close (mv _ mz) (mem_select.mp mz).2 xmem (active_close h)
      unfold close at g l
      unfold within;omega
    have g := pack_close (mv _ mz) (mem_select.mp mz).2 ymem (active_close h)
    unfold close at g u
    unfold within;omega
  obtain ⟨z,mz,b,_,a⟩ := extra p
  obtain ⟨w,mw,t,j,h⟩ := extra z
  exact ⟨_,mz,_,mw,b,t,Ne.symm j,a,h⟩

theorem crowded_cut (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    4 ≤ count (minus n f) (fun q => Neighbours n f Q q ∧ within p q 6) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  have h : Probe.Supported (side n) (packed n g) :=
    ⟨by unfold side;omega,packed_legal hn i,packed_support hn i⟩
  have m := to_pack hn i (prune_plus.mpr ⟨mp,qp⟩)
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  have t := image_marked pm mark
  obtain ⟨q,mq,r,mr,l,u,d⟩ := first_two h m t
  have b := h.four_local (packed_rich hn ok c mp qp mq mr d l u) m t
  let L := select (minus n f) (fun q => Neighbours n f Q q ∧ within p q 6)
  have sub : select (minus (side n) (packed n g)) (fun v => within (pack n p) v 6) ⊆
      L.map (pack n) := by
    intro v hv
    obtain ⟨k,s⟩ := mem_select.mp hv
    obtain ⟨y,my,rfl⟩ := Ledge.remove_source k
    obtain ⟨a,w⟩ := prune_minus.mp my
    have ym : y ∈ cells n := change_mem (List.mem_append.mpr (.inr a))
    exact List.mem_map.mpr ⟨y,mem_select.mpr ⟨a,w,reflect_six hn pm ym s⟩,rfl⟩
  have v := (select_nodup (holes_nodup _ _ _) _).length_le_of_subset sub
  rw [List.length_map] at v
  exact Nat.le_trans b v

end GuardStrips.SquareHall.RigidCut
