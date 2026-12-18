import GuardStrips.Amplification

/-! A purely local Hall principle characterizes stability. It involves
all finite legal test boards, not unknown global maximizers. A violation
is a checkable finite witness against the one-fifth conjecture. -/
namespace GuardStrips.SquareHall
open Rings Arms Hall

def RegularHall : Prop :=
  ∀ n, 20 ≤ n → ∀ f, legal n f →
    Condition (select (plus n f) (regular n)) (minus n f) close 0

theorem regular_iff : RegularHall ↔ Stable := by
  constructor
  · intro h n f c
    obtain ⟨hn,g,win⟩ := c
    have a := h n hn f g.ok (fun _ => True)
    rw [count_true,Nat.add_zero] at a
    have e : (select (plus n f) (regular n)).length = (plus n f).length := by
      have := count_congr (xs:=plus n f) (p:=regular n) (q:=fun _ => True)
        (fun x hx => iff_true_intro (g.add x hx))
      rw [count_true] at this
      exact this
    have u := Nat.le_trans a (count_le _ _)
    have b : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
      balance g.ok (BandRepair.repaired_legal n hn)
    omega
  · intro s n hn f ok p
    let A := fun x => regular n x ∧ p x
    let g := splice n (reference n) f A
    have add (x : Point) (e : x ∈ plus n g) : regular n x := by
      obtain ⟨_,_,v,u⟩ := extras_mem.mp e
      unfold g splice at v
      split at v
      · rename_i t
        exact t.2.1
      split at v <;> omega
    have inside : Interior n g := by
      refine ⟨splice_legal (BandRepair.repaired_legal n hn) ok _,add,?_⟩
      intro x e
      rcases List.mem_append.mp e with a|a
      · exact safe_of_near (add x a) (by unfold close; omega)
      obtain ⟨_,_,u,v⟩ := holes_mem.mp a
      unfold g splice at v
      split at v
      · omega
      split at v
      · rename_i k
        obtain ⟨z,_,r,edge⟩ := k.2
        exact safe_of_near r.1 edge
      omega
    have upper : total n g ≤ total n (reference n) :=
      Nat.le_of_not_gt (fun gain => s n g ⟨hn,inside,gain⟩)
    have a : total n g + count (minus n f) (near (plus n f) close A) =
        total n (reference n) + count (plus n f) A :=
      splice_count (BandRepair.repaired_legal n hn) ok A
    rw [count_select,Nat.add_zero]
    refine Nat.le_trans (show count (plus n f) A ≤ count (minus n f) (near (plus n f) close A)
        by omega) ?_
    apply count_mono
    rintro x _ ⟨y,hy,sel,c⟩
    exact ⟨y,mem_select.mpr ⟨hy,sel.1⟩,sel.2,c⟩

theorem regular_matching_iff :
    Stable ↔ ∀ n, 20 ≤ n → ∀ f, legal n f →
      Nonempty (Matching (select (plus n f) (regular n)) (minus n f) close 0) := by
  rw [← regular_iff]
  exact ⟨fun h n hn f ok => hall (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _)
    (h n hn f ok),fun h n hn f ok => (h n hn f ok).elim fun m =>
      m.condition (select_nodup (extras_nodup _ _ _) _)⟩

theorem fifth_iff_hall :
    Fifth Digits.square ↔ RegularHall ∧ ∃ F, Near F ∧
      SmallArea (fun n => (plus n (F n)).length + (minus n (F n)).length) := by
  rw [regular_iff,fifth_iff_stable_sparse,confinement_iff]
  constructor
  · rintro ⟨s,F,h,a⟩
    exact ⟨s,thin_of_sparse F h a⟩
  · rintro ⟨s,G,w,h,u,b⟩
    refine ⟨s,G,h,?_⟩
    intro c
    obtain ⟨N,H⟩ := sparse_of_thin G w u b c
    exact ⟨N,fun n hn => Nat.le_trans (Nat.mul_le_mul_left c
      (Nat.le_add_right _ (minus n (G n)).length)) (H n hn)⟩

/-- Every repeated copy stays in the same fixed-width diagonal belt. -/
theorem copies_belt {n N k : Nat} (big : n+20*(n*k) ≤ N) (f : Field) :
    Belt N n (copies n N f k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at big
    have room : n+20*(n*k) ≤ N := by omega
    intro q m d
    rw [copies]
    apply Eq.trans _ (ih room q m d)
    apply plant_outside
    intro p h eq
    obtain ⟨x,y⟩ := cells_mem.mp (change_mem h)
    have a := scatter_level room x
    have b := scatter_level room y
    have g : gap N (scatter n N (n*k) p) ≤ n := by
      change level N (shove n N (n*k) p.1) - level N (shove n N (n*k) p.2) +
        (level N (shove n N (n*k) p.2) - level N (shove n N (n*k) p.1)) ≤ n
      rw [a,b]
      unfold level
      omega
    rw [eq] at g
    omega

private theorem attainable (n w : Nat) :
    ∃ s, 20 ≤ n → (∃ f, legal n f ∧ Belt n w f ∧ total n f=s) ∧
      ∀ g, legal n g → Belt n w g → total n g ≤ s := by
  by_cases hn : 20 ≤ n
  · have ub := (exact_square n (by omega)).1
    have ok : legal n (reference n) := BandRepair.repaired_legal n hn
    obtain ⟨s,hit,H⟩ := greatest (fun z => ∃ g, legal n g ∧ Belt n w g ∧ total n g=z)
      (Digits.square n) ⟨_,ub _ ok,_,ok,fun _ _ _ => rfl,rfl⟩
    exact ⟨s,fun _ => ⟨hit,fun g h a => H _ (ub _ h) ⟨g,h,a,rfl⟩⟩⟩
  exact ⟨0,fun h => False.elim (hn h)⟩

noncomputable def beltMax (n w : Nat) := Classical.choose (attainable n w)

theorem belt_spec (n w : Nat) (hn : 20 ≤ n) :
    (∃ f, legal n f ∧ Belt n w f ∧ total n f = beltMax n w) ∧
      ∀ g, legal n g → Belt n w g → total n g ≤ beltMax n w :=
  Classical.choose_spec (attainable n w) hn

theorem belt_amplified {n N k : Nat} {f : Field} (c : Coupon n f)
    (big : n+20*(n*k) ≤ N) (par : n%2=N%2) :
    3*N^2+N+5*k ≤ 5*beltMax N n+34 := by
  obtain ⟨hn,h,g⟩ := c
  obtain ⟨ok,eq⟩ := repeat_coupon hn h big par
  have a := (belt_spec N n (by omega)).2 _ ok (copies_belt big f)
  have b := Nat.mul_le_mul_left k (show total n (reference n)+1 ≤ total n f by omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  have p : 3*N^2+N = 5*total N (reference N) + Corner.adjustment (N%20) :=
    BandRepair.repaired_count N (by omega)
  have := Corner.adjustment_le N
  omega

theorem stable_thin (s : Stable) (w : Nat → Nat) (h : Small w) :
    Fifth (fun n => beltMax n (w n)) := by
  apply fifth_squeeze _ _ h 1560 3120
  intro n hn
  obtain ⟨⟨f,ok,b,eq⟩,H⟩ := belt_spec n (w n) hn
  have ref : legal n (reference n) := BandRepair.repaired_legal n hn
  have lower := H _ ref (fun _ _ _ => rfl)
  have upper := stable_belt s hn ok b
  have := BandRepair.repaired_count n hn
  have := Corner.adjustment_le n
  unfold reference at lower upper
  omega

theorem fixed_iff_stable :
    (∀ w : Nat, Fifth (fun n => beltMax n w)) ↔ Stable := by
  constructor
  · intro rate n f c
    obtain ⟨L,A⟩ := rate n (20*n+1)
    let k := L + n + 40
    let N := n+20*(n*k)
    have b : N%2=n%2 := by unfold N; omega
    have high := belt_amplified (k:=k) (N:=N) c (Nat.le_refl _) b.symm
    have kbig : L ≤ k := by unfold k; omega
    have np := Nat.mul_le_mul_right k (show 1 ≤ n by have := c.1; omega)
    have lo := (A N (by unfold N; omega)).1
    have kl : 40 ≤ k := by unfold k; omega
    have e : k ≤ 5*beltMax N n-(3*N^2+N) := by omega
    have up := Nat.le_trans (Nat.mul_le_mul_left (20*n+1) e) lo
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at up
    unfold N at up
    have : n < k := by unfold k; omega
    omega
  · exact fun h w => stable_thin h (fun _ => w) (small_dom small_zero w 0 (by intros; simp))

theorem width_upgrade :
    (∀ w : Nat, Fifth (fun n => beltMax n w)) ↔
      ∀ w : Nat → Nat, Small w → Fifth (fun n => beltMax n (w n)) :=
  ⟨fun f => stable_thin (fixed_iff_stable.mp f),
   fun all w => all (fun _ => w) (small_dom small_zero w 0 (by intros; simp))⟩

end GuardStrips.SquareHall
