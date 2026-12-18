import GuardStrips.TwinCount
import GuardStrips.ReliefRepair

/-! # Active comparison plans with a bridge reserved in advance

The belt avoids both rare types simultaneously. For any one further
candidate in the overlap range, the exterior banks can be directed
away from it. These are actual injections that can be used to seed
the alternating repair procedure, not just bounds on a single cut.
-/
namespace GuardStrips.Twin
open Rings SquareHall SquareHall.Wing SquareHall.RigidCut SquareHall.PathCharge Hall
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field}

theorem active_reserve (hn : 20≤n) (ok : legal n f) (q : Point)
    (lo : 5≤delta n q) (hi : delta n q≤10) (nr : ¬Bank.rare n q) :
    Condition (select (requests n f) (Bridge.banks n))
      (select (minus n f) (fun y => y≠q)) (Active n f) 0 := by
  apply lift_condition hn ok
  intro g v Q
  rw [count_select (requests n g),count_select (minus n g),Nat.add_zero]
  by_cases mq : q ∈ minus n g
  · have no : ¬Bank.Twin n g (Bank.east n Q) q :=
      fun t => nr ((Bank.span (A:=Bank.east n Q) (fun _ _ h => h.1) mq t).2 hi)
    refine Nat.le_trans (Bank.banks_cut hn v no lo) (count_mono ?_)
    rintro y _ ⟨⟨p,m,⟨a,b⟩,e⟩,j⟩
    exact ⟨j,p,mem_select.mpr ⟨m,a⟩,b,e⟩
  refine Nat.le_trans (Bridge.bank_bound (outer_condition hn v) Q) (count_mono ?_)
  rintro y my ⟨p,m,⟨a,b⟩,e⟩
  exact ⟨fun d => mq (d ▸ my),p,mem_select.mpr ⟨m,a⟩,b,e⟩

theorem active_belt (cert : Certificate n) (hn : 20≤n) (ok : legal n f) :
    Condition (select (requests n f) (Bridge.belt n))
      (select (minus n f) (fun y => Ledge.flank n y ∧ ¬Bank.rare n y)) (Active n f) 0 := by
  intro Q
  rw [count_select (requests n f),count_select (minus n f),Nat.add_zero]
  refine Nat.le_trans (active_bound cert hn ok Q) (count_mono ?_)
  rintro y _ ⟨⟨c,p,m,⟨a,b⟩,e⟩,j⟩
  exact ⟨⟨c,j⟩,p,mem_select.mpr ⟨m,a⟩,b,e⟩

theorem reserved (cert : Certificate n) (hn : 20≤n) (ok : legal n f) (q : Point)
    (lo : 5≤delta n q) (hi : delta n q≤10) (nr : ¬Bank.rare n q) :
    ∃ G, Plan n f G ∧
      (∀ p ∈ requests n f, sector n p=0 → G p≠q) ∧
      (∀ p ∈ requests n f, sector n p=2 → ¬Bank.rare n (G p)) := by
  have hx : (requests n f).Nodup := select_nodup (extras_nodup _ _ _) _
  have hy : (minus n f).Nodup := holes_nodup _ _ _
  obtain ⟨A,a,u⟩ := perfect (select_nodup hx _) (select_nodup hy _)
    (active_reserve hn ok q lo hi nr)
  obtain ⟨B,b,w⟩ := perfect (select_nodup hx _) (select_nodup hy _)
    (active_belt cert hn ok)
  obtain ⟨K,k⟩ := plan hn ok
  let G := fun p => if sector n p=0 then A p else if sector n p=1 then K p else B p
  have a0 {p} (mp : p ∈ requests n f) (e : sector n p=0) :
      p ∈ select (requests n f) (Bridge.banks n) := by
    refine mem_select.mpr ⟨mp,?_⟩
    have := color n p
    unfold Bridge.banks;omega
  have b2 {p} (mp : p ∈ requests n f) (e : sector n p=2) :
      p ∈ select (requests n f) (Bridge.belt n) := by
    refine mem_select.mpr ⟨mp,?_⟩
    have := color n p
    unfold Bridge.belt;omega
  have covered (p) (mp : p ∈ requests n f) :
      (G p ∈ minus n f ∧ Active n f p (G p)) ∧ band (sector n p) (delta n (G p)) := by
    rcases color n p with ⟨e,_⟩|⟨e,_⟩|⟨e,d⟩
    · obtain ⟨my,t⟩ := a p (a0 mp e)
      have s := close_scope n (active_close t)
      have eq : G p = A p := by simp [G,e]
      rw [eq]
      exact ⟨⟨(mem_select.mp my).1,t⟩,Or.inl ⟨e,by unfold scope at s; omega⟩⟩
    · rw [show G p=K p by simp [G,e]]
      exact ⟨k.maps.pay _ mp,k.range _ mp⟩
    · obtain ⟨my,t⟩ := b p (b2 mp e)
      obtain ⟨h,r,_⟩ := mem_select.mp my
      rw [show G p = B p by simp [G,e]]
      refine ⟨⟨h,t⟩,Or.inr (.inr ⟨e,?_⟩)⟩
      have := delta_step (n:=n) (active_close t)
      have := Bridge.abs_gap n (B p)
      unfold Ledge.flank at r
      omega
  refine ⟨G,⟨⟨fun p h => (covered p h).1,?_⟩,fun p h => (covered p h).2⟩,?_,?_⟩
  · intro x mx y my eq d
    rcases color n x with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact u _ (a0 mx e) _ (a0 my (d.symm.trans e)) (by simpa [G,←d,e] using eq)
    · exact k.maps.inj _ mx _ my (by simpa [G,←d,e] using eq) d
    · exact w _ (b2 mx e) _ (b2 my (d.symm.trans e)) (by simpa [G,←d,e] using eq)
  · intro p mp e
    rw [show G p = A p by simp [G,e]]
    exact (mem_select.mp (a _ (a0 mp e)).1).2
  · intro p mp e
    rw [show G p = B p by simp [G,e]]
    exact (mem_select.mp (b _ (b2 mp e)).1).2.2

/-- No joint use by the banks and the positive belt at any one
prescribed hole, with no condition on its offset or phase. All rare
sites are reserved against such joint use at the same time. -/
theorem one_bridge (cert : Certificate n) (hn : 20≤n) (ok : legal n f) (q : Point) :
    ∃ G, Plan n f G ∧
      (∀ p ∈ requests n f, sector n p=2 → ¬Bank.rare n (G p)) ∧
      (∀ p ∈ requests n f, sector n p=0 → ∀ z ∈ requests n f, sector n z=2 →
        G p=G z → G p≠q) := by
  obtain ⟨w,lo,hi,nr,pick⟩ : ∃ w : Point, 5≤delta n w ∧ delta n w≤10 ∧ ¬Bank.rare n w ∧
      (5≤delta n q → delta n q≤10 → ¬Bank.rare n q → w=q) := by
    by_cases good : 5≤delta n q ∧ delta n q≤10 ∧ ¬Bank.rare n q
    · exact ⟨q,good.1,good.2.1,good.2.2,fun _ _ _ => rfl⟩
    have eq : delta n (5,0)=5 := by simp only [delta,level];omega
    exact ⟨(5,0),by omega,by omega,by unfold Bank.rare;omega,
      fun a b c => False.elim (good ⟨a,b,c⟩)⟩
  obtain ⟨G,a,b,h⟩ := reserved cert hn ok w lo hi nr
  refine ⟨G,a,h,?_⟩
  intro x mx i z mz j eq e
  have u := a.range _ mx
  have v := a.range _ mz
  have r := h z mz j
  rw [e] at u
  rw [←eq,e] at v r
  unfold band at u v
  have y := pick (by omega) (by omega) r
  exact b x mx i (e.trans y.symm)

end GuardStrips.Twin
