import GuardStrips.Cluster
import GuardStrips.RigidCutPrice

/-! # The five-hole cluster persists on every original active circuit.
Separation implies strict reverse Hall by circuit minimality. Packing
transports this implication, not arbitrary legal reversals. -/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Normal Probe
set_option maxHeartbeats 1800000
variable {n : Nat} {f : Field} {p q : Point} {Q I J : Point → Prop}

theorem reverse_cut (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (sep : ∀ p ∈ requests n f, Q p → ∀ q ∈ minus n f, ¬I p → J q → ¬Active n f p q)
    (pos : 0 < count (minus n f) (fun q => J q ∧ Neighbours n f Q q)) :
    count (minus n f) (fun q => J q ∧ Neighbours n f Q q) <
      count (requests n f) (fun p => I p ∧ Q p) := by
  obtain ⟨q,hq,j,x,hx,u,e⟩ := count_pos.mp pos
  let A := fun p => ¬I p ∧ Q p
  have l : count (requests n f) A ≤ count (minus n f) (Neighbours n f A) :=
    c.below A (fun _ _ h => h.2) ⟨x,hx,u,fun a => sep x hx u q hq a.1 j e⟩
  have r : count (minus n f) (Neighbours n f A) ≤
      count (minus n f) (fun q => ¬J q ∧ Neighbours n f Q q) := by
    apply count_mono
    rintro y my ⟨v,mv,⟨b,t⟩,a⟩
    exact ⟨fun g => sep v mv t y my b g a,v,mv,t,a⟩
  have b : count (requests n f) Q = count (minus n f) (Neighbours n f Q)+1 := c.balance
  rw [← count_split (requests n f) I Q,← count_split (minus n f) J (Neighbours n f Q),
    count_select (requests n f) I,count_select (requests n f) (fun x => ¬I x),
    count_select (minus n f) J,count_select (minus n f) (fun x => ¬J x)] at b
  unfold A at l r
  omega

theorem of_circuit (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q) :
    Strong (side n) (packed n (prune n f Q)) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  refine ⟨⟨by unfold side;omega,packed_legal hn i,packed_support hn i⟩,?_⟩
  intro D F sep pos
  let I := fun p => D (pack n p)
  let J := fun q => F (pack n q)
  have l : count (minus (side n) (packed n g)) F ≤
      count (minus n f) (fun q => J q ∧ Neighbours n f Q q) := by
    have sub : select (minus (side n) (packed n g)) F ⊆
        (select (minus n f) (fun q => J q ∧ Neighbours n f Q q)).map (pack n) := by
      intro x mx
      obtain ⟨k,a⟩ := mem_select.mp mx
      obtain ⟨y,my,rfl⟩ := Ledge.remove_source k
      obtain ⟨b,t⟩ := prune_minus.mp my
      exact List.mem_map.mpr ⟨y,mem_select.mpr ⟨b,a,t⟩,rfl⟩
    have t := (select_nodup (holes_nodup _ _ _) _).length_le_of_subset sub
    rw [List.length_map] at t
    exact t
  have r : count (requests n f) (fun p => I p ∧ Q p) ≤
      count (plus (side n) (packed n g)) D := by
    let X := select (requests n f) (fun p => I p ∧ Q p)
    have nd : (X.map (pack n)).Nodup := List.pairwise_map.mpr
      ((select_nodup c.nodup _).imp fun e h => e (pack_inj hn _ _ h))
    have sub : X.map (pack n) ⊆ select (plus (side n) (packed n g)) D := by
      intro x m
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨k,a,t⟩ := mem_select.mp h
      exact mem_select.mpr ⟨to_pack hn i (prune_plus.mpr ⟨k,t⟩),a⟩
    have t := nd.length_le_of_subset sub
    rw [List.length_map] at t
    exact t
  apply Nat.lt_of_le_of_lt l
  apply Nat.lt_of_lt_of_le _ r
  apply reverse_cut c _ (Nat.lt_of_lt_of_le pos l)
  intro p mp a q mq b j e
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  have qm : q ∈ cells n := change_mem (List.mem_append.mpr (.inr mq))
  have gq : pack n q ∈ minus (side n) (packed n g) := by
    have m : q ∈ minus n g := prune_minus.mpr ⟨mq,p,mp,a,e⟩
    have h : q ∈ changeSet n g (reference n) := List.mem_append.mpr (.inr m)
    have eq := pack_agrees qm (i.support q h)
    have src := plant_image (b:=reference (side n)) i.ok
      (BandRepair.repaired_legal n hn) (pack_inj hn) qm eq
    have bound := cells_mem.mp (pack_mem qm)
    obtain ⟨_,_,one,zero⟩ := holes_mem.mp m
    exact holes_mem.mpr ⟨bound.1,bound.2,eq.trans one,src.trans zero⟩
  exact sep _ (to_pack hn i (prune_plus.mpr ⟨mp,a⟩)) _ gq b j
    (pack_close pm (mem_select.mp mp).2 qm (active_close e))

theorem strong_five (c : Strong n f) (m : p ∈ plus n f) (a : Bridge.marked n p) :
    5 ≤ count (minus n f) (fun q => within p q 10) := by
  obtain ⟨q,hq,r,hr,l,u,d⟩ := first_two c.toSupported m a
  have extra (v : Point) : ∃ t ∈ plus n f, t≠p ∧ t≠v ∧ within p t 4 := by
    apply Classical.byContradiction
    intro no
    have s : count (plus n f) (fun z => z=p ∨ z=v) ≤ 2 := by
      apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
        (show select (plus n f) (fun z => z=p ∨ z=v) ⊆ [p,v] from ?_)
      intro t mt
      simpa only [List.mem_cons,List.mem_nil_iff,or_false] using (mem_select.mp mt).2
    have g : 2 ≤ count (minus n f) (fun z => z=q ∨ z=r) := by
      apply (show [q,r].Nodup by simp [d]).length_le_of_subset
      intro t mt
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mt
      exact mem_select.mpr ⟨by rcases mt with e|e <;> subst t <;> assumption,mt⟩
    apply Nat.not_lt_of_le (Nat.le_trans s g)
    apply c.strict _ (by omega)
    intro t ht y _ ne e b
    refine no ⟨t,ht,fun h => ne (.inl h),fun h => ne (.inr h),?_⟩
    rcases e with eq|eq <;> subst y <;> unfold close at b l u <;> unfold within <;> omega
  obtain ⟨z,hz,nz,_,bz⟩ := extra p
  obtain ⟨w,hw,nw,ne,bw⟩ := extra z
  exact upgrade c m a certified (c.toSupported.four_local
    ⟨z,hz,w,hw,nz,nw,Ne.symm ne,bz,bw⟩ m a)
theorem tag_ten (hn : 20 ≤ n) (i j : Nat) (e s d t : Bool)
    (l : level n i + start n e s ≤ level n j + start n d t+10)
    (r : level n j + start n d t ≤ level n i + start n e s+10) : e = d ∧ s = t := by
  have a : level n i ≤ n := by unfold level; omega
  have b : level n j ≤ n := by unfold level; omega
  have c : origin n e s ≤ 5 := by unfold origin; split <;> omega
  have f : origin n d t ≤ 5 := by unfold origin; split <;> omega
  unfold start at l r
  cases e <;> cases s <;> cases d <;> cases t <;>
    simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> first | simp | omega
  all_goals omega

theorem reflect_ten (hn : 20≤n) (m : p ∈ cells n) (a : q ∈ cells n)
    (h : within (pack n p) (pack n q) 10) : within p q 10 := by
  rw [pack_eq m,pack_eq a] at h
  simp only [within,offset] at h
  obtain ⟨e,s⟩ := tag_ten hn _ _ _ _ _ _ h.1 h.2.1
  rw [e,s] at h
  simp only [high,decide_eq_decide] at e s
  rw [cells_mem] at m a
  unfold within
  unfold level at h
  omega

theorem crowded_cut (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    5 ≤ count (minus n f) (fun q => Neighbours n f Q q ∧ within p q 10) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  have h := of_circuit hn ok c
  have m := to_pack hn i (prune_plus.mpr ⟨mp,qp⟩)
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  have t := image_marked pm mark
  have b := strong_five h m t
  let L := select (minus n f) (fun q => Neighbours n f Q q ∧ within p q 10)
  have sub : select (minus (side n) (packed n g)) (fun v => within (pack n p) v 10) ⊆
      L.map (pack n) := by
    intro v hv
    obtain ⟨k,s⟩ := mem_select.mp hv
    obtain ⟨y,my,rfl⟩ := Ledge.remove_source k
    obtain ⟨a,w⟩ := prune_minus.mp my
    have ym : y ∈ cells n := change_mem (List.mem_append.mpr (.inr a))
    exact List.mem_map.mpr ⟨y,mem_select.mpr ⟨a,w,reflect_ten hn pm ym s⟩,rfl⟩
  have v := (select_nodup (holes_nodup _ _ _) _).length_le_of_subset sub
  rw [List.length_map] at v
  exact Nat.le_trans b v

end GuardStrips.SquareHall.RigidCut.Cluster
