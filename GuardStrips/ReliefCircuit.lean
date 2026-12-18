import GuardStrips.ReliefPath

/-! # The exact blocked cut and its circuits

Every subset T of failed roots generates a cut of deficiency |T| by
union of alternating closures. No disjointness is required. A single
failed root generates a circuit, with switchable missing vertex.
-/
namespace GuardStrips.Hall.Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P T Q : α → Prop} {F : α → β} {r z : α}

private theorem distinct (hx : xs.Nodup) (m : Route xs ys R P F)
    (sub : ∀ x ∈ xs, Q x → P x) : ((select xs Q).map F).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (select_nodup hx Q)
  intro x y a b ne eq
  obtain ⟨mx,qx⟩ := mem_select.mp a
  obtain ⟨my,qy⟩ := mem_select.mp b
  exact ne (m.inj x mx (sub x mx qx) y my (sub y my qy) eq)

theorem Route.cut (m : Route xs ys R P F) (hx : xs.Nodup)
    (sub : ∀ x ∈ xs, Q x → P x) :
    count xs Q ≤ count ys (near xs R Q) := by
  have incl : (select xs Q).map F ⊆ select ys (near xs R Q) := by
    intro y e
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp e
    obtain ⟨h,q⟩ := mem_select.mp mem
    obtain ⟨a,b⟩ := m.pay x h (sub x h q)
    exact mem_select.mpr ⟨a,x,h,q,b⟩
  simpa only [List.length_map,count] using (distinct hx m sub).length_le_of_subset incl

/-- A union of rooted alternating closures. -/
def patch (xs : List α) (R : α → β → Prop) (P : α → Prop) (F : α → β)
    (T : α → Prop) (x : α) := ∃ r ∈ xs, T r ∧ Reach xs R P F r x

theorem owner (none : ∀ r ∈ xs, T r → ¬Escape xs ys R P F r)
    {y : β} (hy : y ∈ ys) (h : near xs R (patch xs R P F T) y) :
    ∃ z ∈ xs, patch xs R P F T z ∧ P z ∧ F z = y := by
  obtain ⟨x,mx,⟨r,mr,t,u⟩,e⟩ := h
  have used : Used xs P F y :=
    Classical.byContradiction (fun a => none r mr t ⟨y,hy,⟨x,mx,u,e⟩,a⟩)
  obtain ⟨z,mz,p,rfl⟩ := used
  exact ⟨z,mz,⟨r,mr,t,.next u mz p e⟩,p,rfl⟩

theorem balance (hx : xs.Nodup) (hy : ys.Nodup) (m : Route xs ys R P F)
    (miss : ∀ r ∈ xs, T r → ¬P r) (none : ∀ r ∈ xs, T r → ¬Escape xs ys R P F r) :
    count xs (patch xs R P F T) = count ys (near xs R (patch xs R P F T)) + count xs T := by
  let C := patch xs R P F T
  have perm : ((select xs (fun x => P x ∧ C x)).map F).Perm (select ys (near xs R C)) := by
    apply (List.perm_ext_iff_of_nodup (distinct hx m (fun _ _ h => h.1)) (select_nodup hy _)).mpr
    intro y
    rw [List.mem_map,mem_select]
    constructor
    · rintro ⟨x,mx,rfl⟩
      obtain ⟨a,p,c⟩ := mem_select.mp mx
      exact ⟨(m.pay x a p).1,x,a,c,(m.pay x a p).2⟩
    · rintro ⟨my,v⟩
      obtain ⟨x,mx,c,p,e⟩ := owner none my v
      exact ⟨x,mem_select.mpr ⟨mx,p,c⟩,e⟩
  have paid : count xs (fun x => P x ∧ C x) = count ys (near xs R C) := by
    simpa only [count,List.length_map] using perm.length_eq
  have unpaid : count xs (fun x => ¬ P x ∧ C x) = count xs T := by
    apply count_congr
    intro x mx
    constructor
    · rintro ⟨np,r,_,t,w⟩
      exact (w.status.resolve_left np).symm ▸ t
    · exact fun t => ⟨miss x mx t,x,mx,t,.root⟩
  have h := count_split xs P C
  rw [count_select,count_select,paid,unpaid] at h
  exact h.symm

/-- The fundamental circuit of an unsuccessful insertion is exactly
the reachable set, not just some deficient subset of it. -/
theorem fundamental (hx : xs.Nodup) (hy : ys.Nodup) (m : Route xs ys R P F)
    (hr : r ∈ xs) (np : ¬P r) (stop : ¬Escape xs ys R P F r) :
    Circuit xs ys R (Reach xs R P F r) := by
  let t := fun x => x=r
  have one : count xs t = 1 := by
    have sub : select xs t ⊆ [r] := fun _ h => List.mem_singleton.mpr (mem_select.mp h).2
    have hi : count xs t ≤ 1 := (select_nodup hx t).length_le_of_subset sub
    have lo : 0 < count xs t := count_pos.mpr ⟨r,hr,rfl⟩
    omega
  have eq : patch xs R P F t = Reach xs R P F r := by
    funext x; apply propext
    exact ⟨fun ⟨z,_,e,u⟩ => (show z=r from e) ▸ u,fun u => ⟨r,hr,rfl,u⟩⟩
  refine ⟨hx,?_,?_⟩
  · have a := balance (T:=t) hx hy m (fun z _ e => (show z=r from e).symm ▸ np)
      (fun z _ e => (show z=r from e).symm ▸ stop)
    rw [one,eq] at a
    exact a
  · rintro q sub ⟨z,_,w,out⟩
    obtain ⟨G,u⟩ := pivot m w
    exact u.route.cut hx (fun a h k => ⟨(sub a h k).status, fun d => out (d ▸ k)⟩)

theorem escape_iff (hx : xs.Nodup) (hy : ys.Nodup) (m : Route xs ys R P F)
    (hr : r ∈ xs) (np : ¬P r) :
    Escape xs ys R P F r ↔ ∃ G, Route xs ys R (add P r) G := by
  constructor
  · intro h
    obtain ⟨G,u,_⟩ := augment m h
    exact ⟨G,u⟩
  · rintro ⟨G,u⟩
    apply Classical.byContradiction
    intro stop
    have c := fundamental hx hy m hr np stop
    have b := u.cut (Q:=Reach xs R P F r) hx (fun _ _ q => q.status)
    rw [c.balance] at b
    omega

/-- Any one-hole assignment of a circuit is rigid in the following
sense: every vertex must be reachable from the omitted vertex. -/
theorem all_reached (hy : ys.Nodup) (c : Circuit xs ys R Q)
    (hr : r ∈ xs) (qr : Q r)
    (m : Route xs ys R (fun x => Q x ∧ x≠r) F) (z : α) (hz : z ∈ xs) (qz : Q z) :
    Reach xs R (fun x => Q x ∧ x≠r) F r z := by
  let S := fun x => Q x ∧ x≠r
  have stop : ¬Escape xs ys R S F r := by
    intro go
    obtain ⟨G,t,_⟩ := augment m go
    have b := t.cut (Q:=Q) c.nodup (fun x _ q => by
      by_cases e : x=r
      · exact .inr e
      exact .inl ⟨q,e⟩)
    rw [c.balance] at b
    omega
  have a := fundamental c.nodup hy m hr (fun d => d.2 rfl) stop
  apply Classical.byContradiction
  intro no
  have le := c.below (Reach xs R S F r) (by
    intro x _ p
    rcases p.status with h | h
    · exact h.1
    · exact h.symm ▸ qr) ⟨z,hz,qz,no⟩
  rw [a.balance] at le
  exact Nat.not_succ_le_self _ le

end GuardStrips.Hall.Relief
