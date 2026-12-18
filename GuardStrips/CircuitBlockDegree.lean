import GuardStrips.CircuitBlock

/-! # Every regular request needs two active holes, marked or not

Against a single insertion, even the most favourable position of a
single deletion leaves a failed window. Outside the masked offsets
the test depends only on the parity of the larger coordinate. -/
namespace GuardStrips.SquareHall.RigidCut.CircuitBlock
open Hall Rings Wing Normal
set_option maxHeartbeats 2200000

private def trial (x y i j : Nat) : Field := fun a b =>
  if a=2 ∧ b=2 then 1 else if a=i ∧ b=j then 0 else template (x+a-2) (y+b-2)

private def fails (x y i j : Nat) : Prop :=
  template x y = 0 →
    ∃ z ∈ cells 3, 0 < trial x y i j (z.1+1) (z.2+1) ∧
      4 < around (fun a b => trial x y i j (z.1+a) (z.2+b))

private def scan (x y i j : Nat) : Bool :=
  decide (template x y ≠ 0) || (cells 3).any fun z =>
    decide (0 < trial x y i j (z.1+1) (z.2+1) ∧
      4 < around (fun a b => trial x y i j (z.1+a) (z.2+b)))

private theorem finite : ∀ t : Fin 10, ∀ d : Fin 12, ∀ i j : Fin 5,
    scan (10+t.val) (10+t.val+d.val) i.val j.val = true ∧
    scan (10+t.val+d.val) (10+t.val) i.val j.val = true := by native_decide

private theorem transfer {x y u v i j : Nat} (s : scan u v i j = true)
    (eq : ∀ a b, a≤4 → b≤4 → template (x+a-2) (y+b-2) = template (u+a-2) (v+b-2)) :
    fails x y i j := by
  intro e
  have d := eq 2 2 (by decide) (by decide)
  simp only [Nat.add_sub_cancel] at d
  simp only [scan,← d,e,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    List.any_eq_true,decide_eq_true_eq] at s
  obtain ⟨z,m,p,l⟩ := s
  have := cells_mem.mp m
  have w (a b : Nat) (ha : a≤2) (hb : b≤2) :
      trial x y i j (z.1+a) (z.2+b) = trial u v i j (z.1+a) (z.2+b) := by
    unfold trial
    rw [eq _ _ (by omega) (by omega)]
  refine ⟨z,m,?_,?_⟩
  · rwa [w _ _ (by decide) (by decide)]
  dsimp only [around]
  rw [w 0 0 (by decide) (by decide),w 1 0 (by decide) (by decide),
    w 2 0 (by decide) (by decide),w 0 1 (by decide) (by decide),
    w 2 1 (by decide) (by decide),w 0 2 (by decide) (by decide),
    w 1 2 (by decide) (by decide),w 2 2 (by decide) (by decide)]
  exact l

private theorem far (a b c : Nat) (h : a+5≤b) (l : a+5≤c) (e : b%2=c%2) :
    template a b = template a c ∧ template b a = template c a := by
  have sb : Diagonal.stripe a b = Diagonal.stripe a c := by
    unfold Diagonal.stripe
    split
    · rfl
    split
    · rfl
    omega
  rw [left_stripe a b (by omega),left_stripe a c (by omega),right_stripe b a (by omega),
    right_stripe c a (by omega),sb]
  exact ⟨rfl,rfl⟩

private theorem pair (x d i j : Nat) (hx : 12≤x) (hi : i≤4) (hj : j≤4) :
    fails x (x+d) i j ∧ fails (x+d) x i j := by
  let a := 10+x%10
  let b := if d≤9 then d else 10+d%2
  let k := x/10-1
  have hw (u v : Nat) (hu : u≤4) (hv : v≤4) :
      template (x+u-2) (x+d+v-2) = template (a+u-2) (a+b+v-2) ∧
      template (x+d+v-2) (x+u-2) = template (a+b+v-2) (a+u-2) := by
    have e : x=a+10*k := by unfold a k;omega
    rw [show x+u-2=a+u-2+10*k by unfold a at *;omega,
      show x+d+v-2=a+d+v-2+10*k by unfold a at *;omega,template_period,template_period]
    unfold b
    split
    · exact ⟨rfl,rfl⟩
    exact far _ _ _ (by omega) (by omega) (by omega)
  have t := finite ⟨x%10,by omega⟩ ⟨b,by unfold b;split <;> omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩
  exact ⟨transfer t.1 (fun u v l r => (hw u v l r).1),transfer t.2 (fun u v l r => (hw v u r l).2)⟩

private theorem witness (x y i j : Nat) (hx : 12≤x) (hy : 12≤y) (hi : i≤4) (hj : j≤4) :
    fails x y i j := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (pair x d i j hx hi hj).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (pair y d i j hy hi hj).2

variable {n : Nat} {f : Field} {p : Point} {Q : Point → Prop}

private theorem position (a : NW n p) (l : (minus n f).length ≤ 1) :
    ∃ i ≤ 4, ∃ j ≤ 4, ∀ u v, u ≤ 4 → v ≤ 4 →
      (p.1+u-2,p.2+v-2) ∈ minus n f → u=i ∧ v=j := by
  unfold NW at a
  by_cases h : ∃ i ≤ 4, ∃ j ≤ 4, (p.1+i-2,p.2+j-2) ∈ minus n f
  · obtain ⟨i,b,j,c,m⟩ := h
    refine ⟨i,b,j,c,?_⟩
    intro u v _ _ t
    generalize minus n f = xs at l m t
    cases xs with
    | nil => simp at m
    | cons x xs =>
      have e : xs=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at l;omega)
      subst xs
      have eq := (List.mem_singleton.mp t).trans (List.mem_singleton.mp m).symm
      simp only [Prod.mk.injEq] at eq
      omega
  exact ⟨0,by decide,0,by decide,fun u v b c m => False.elim (h ⟨u,b,v,c,m⟩)⟩

theorem two_holes (s : Probe.Supported n f) (m : p ∈ plus n f) :
    2 ≤ (minus n f).length := by
  apply Nat.le_of_not_gt
  intro few
  have a := s.support p (List.mem_append.mpr (.inl m))
  obtain ⟨i,b,j,c,h⟩ := position a (show (minus n f).length ≤ 1 by omega)
  unfold NW at a
  have t : template p.1 p.2 = 0 := by
    rw [← nw_reference (n:=n) (by omega) (by omega)]
    exact (extras_mem.mp m).2.2.2
  obtain ⟨z,mz,pop,over⟩ := witness p.1 p.2 i j (by omega) (by omega) b c t
  have em := cells_mem.mp mz
  have same (u v : Nat) (hu : u≤4) (hv : v≤4) :
      trial p.1 p.2 i j u v ≤ f (p.1+u-2) (p.2+v-2) := by
    unfold trial
    split
    · rename_i hv
      obtain ⟨rfl,rfl⟩ := hv
      simp only [Nat.add_sub_cancel,(extras_mem.mp m).2.2.1,Nat.le_refl]
    split
    · exact Nat.zero_le _
    rename_i out
    rw [← nw_reference (n:=n) (by omega) (by omega)]
    have one : reference n (p.1+u-2) (p.2+v-2) ≤ 1 :=
      bit (BandRepair.repaired_legal n s.large) (by omega) (by omega)
    apply Nat.le_of_not_gt
    intro gt
    apply out
    apply h u v hu hv
    rw [holes_mem]
    simp only
    omega
  have zc := same (z.1+1) (z.2+1) (by omega) (by omega)
  rw [show p.1+(z.1+1)-2=p.1+z.1-1 by omega,
      show p.2+(z.2+1)-2=p.2+z.2-1 by omega] at zc
  have ok := s.ok (p.1+z.1-1) (p.2+z.2-1) (by omega) (by omega)
  have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
  have top := Nat.mul_le_mul (cap (p.1+z.1-1)) (cap (p.2+z.2-1))
  have win (u v : Nat) (hu : u≤2) (hv : v≤2) :
      trial p.1 p.2 i j (z.1+u) (z.2+v) ≤ window f n (p.1+z.1-1) (p.2+z.2-1) u v := by
    unfold window pad
    rw [ite_eq_right (by omega),show p.1+z.1-1+u-1=p.1+(z.1+u)-2 by omega,
      show p.2+z.2-1+v-1=p.2+(z.2+v)-2 by omega]
    exact same _ _ (by omega) (by omega)
  have l : around (fun u v => trial p.1 p.2 i j (z.1+u) (z.2+v)) ≤
      around (window f n (p.1+z.1-1) (p.2+z.2-1)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact win _ _ (by decide) (by decide)
  omega

theorem two_active (hn : 20≤n) (ok : legal n f) (m : p ∈ requests n f) (h : Q p) :
    2 ≤ count (minus n f) (Neighbours n f Q) := by
  let g := prune n f Q
  have u := pruned_interior hn ok Q
  have c : Probe.Supported (side n) (packed n g) :=
    ⟨by unfold side;omega,packed_legal hn u,packed_support hn u⟩
  have del : (minus (side n) (packed n g)).length ≤ count (minus n f) (Neighbours n f Q) := by
    have sub : minus (side n) (packed n g) ⊆ (select (minus n f) (Neighbours n f Q)).map (pack n) := by
      intro z mz
      obtain ⟨y,my,rfl⟩ := Ledge.remove_source mz
      exact List.mem_map.mpr ⟨y,mem_select.mpr (prune_minus.mp my),rfl⟩
    have t := (holes_nodup _ _ _).length_le_of_subset sub
    rw [List.length_map] at t
    exact t
  exact Nat.le_trans (two_holes c (to_pack hn u (prune_plus.mpr ⟨m,h⟩))) del

def pairA : List Point := [(21,33),(21,35)]
def pairD : List Point := [(20,34),(22,34)]
def pairBoard : Field := fun x y =>
  if (x,y) ∈ pairA then 1 else if (x,y) ∈ pairD then 0 else reference 140 x y

private theorem checked :
    ((cells 140).all fun p =>
      decide (test (span 140 p.1 * span 140 p.2 - 1) (window pairBoard 140 p.1 p.2))) = true ∧
    plus 140 pairBoard = pairA ∧ minus 140 pairBoard = pairD ∧
    ((pairA ++ pairD).all fun p =>
      decide ((12 ≤ p.1 ∧ 2*p.1+54 ≤ 140) ∧ (12 ≤ p.2 ∧ 2*p.2+54 ≤ 140))) = true ∧
    (pairA.all fun p => decide (¬exception (delta 140 p) (phase 140 p))) = true := by
  native_decide

/-- A tight pair exists when marks are omitted. Each of its singleton
cuts also attains the lower bound of two active holes. -/
theorem unmarked_sharp :
    legal 140 pairBoard ∧ (∀ p ∈ changeSet 140 pairBoard (reference 140), NW 140 p) ∧
    requests 140 pairBoard = pairA ∧ minus 140 pairBoard = pairD ∧
    (requests 140 pairBoard).length = 2 ∧
    (∀ p ∈ requests 140 pairBoard, ¬Bridge.marked 140 p) ∧
    (∀ Q, (∃ p ∈ requests 140 pairBoard, Q p) →
      count (minus 140 pairBoard) (Neighbours 140 pairBoard Q) = 2) := by
  obtain ⟨v,a,d,w,h⟩ := checked
  have ok : legal 140 pairBoard := by
    intro x y hx hy
    have z := of_decide_eq_true (List.all_eq_true.mp v (x,y) (cells_mem.mpr ⟨hx,hy⟩))
    have e : window pairBoard 140 x y 1 1 = pairBoard x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    simpa only [test,e] using z
  have s : ∀ p ∈ changeSet 140 pairBoard (reference 140), NW 140 p := by
    change ∀ p ∈ plus 140 pairBoard ++ minus 140 pairBoard, NW 140 p
    rw [a,d]
    simp only [List.all_eq_true,decide_eq_true_eq] at w
    exact w
  have r := (Layer.all_requests ok s).trans a
  refine ⟨ok,s,r,d,by rw [r];rfl,?_,?_⟩
  · rw [r]
    simp only [List.all_eq_true,decide_eq_true_eq] at h
    exact h
  rintro Q ⟨p,m,t⟩
  exact Nat.le_antisymm (Nat.le_trans (count_le _ _) (by rw [d];decide))
    (two_active (by decide) ok m t)

end GuardStrips.SquareHall.RigidCut.CircuitBlock
