import GuardStrips.CircuitRigidity

/-! # A reversible missing site rules out a five-site cloud

Include the missing old site q in the common bounding box. If all
five vacant sites of a 3 by 3 box were free, a nonadjacent pair
would have to overload the central site. That site would either
be empty itself or have at most two occupied neighbours before
insertion. Neither alternative allows the required tight witness. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Hall Rings
set_option maxHeartbeats 3000000

private def put (w p : Point) : Point := (w.1+p.1,w.2+p.2)

private def vac (s : Field) :=
  (cells 3).filter fun p => decide (s (6+p.1) (6+p.2) = 0)

private def mask (s : Field) (q : Point) : Field := fun i j =>
  if (i,j)=q ∨ (i,j) ∈ vac s then 0 else 1

private instance (p q : Point) : Decidable (sees p q) := by
  unfold sees; infer_instance

private def force (s : Field) (a b : Point) : Bool :=
  decide (¬sees a b) && ((cells 5).all fun z =>
    decide (sees z (put (1,1) a) → sees z (put (1,1) b) →
      z = (2,2) ∨ z ∈ (vac s).map (put (1,1))))

private def verify (_ : Bool) (s : Field) : Bool :=
  decide ((vac s).length ≤ 5) &&
  (decide ((vac s).length < 5) ||
    (((vac s).any fun a => (vac s).any fun b => force s a b) &&
      ((cells 3).all fun q => decide (q ∉ vac s →
        mask s q 1 1 = 0 ∨ around (mask s q) ≤ 2))))

private theorem checked :
    ∀ i : Fin 10, ∀ j : Fin 19,
      verify true (Twin.sample (10+i.val,10+i.val+j.val)) = true ∧
      (j.val ≤ 4 → verify true (Twin.sample (10+i.val+j.val,10+i.val)) = true) ∧
      (4 ≤ j.val → verify false (Twin.sample (10+i.val+j.val,10+i.val)) = true) := by
  native_decide

private theorem bottom (xs : List Point) (r : Point → Nat) (pos : 0 < xs.length) :
    ∃ p ∈ xs, ∀ q ∈ xs, r p ≤ r q := by
  induction xs with
  | nil => simp at pos
  | cons p ps ih =>
    by_cases b : 0 < ps.length
    · obtain ⟨y,m,u⟩ := ih b
      rcases Nat.le_total (r p) (r y) with t|t
      · exact ⟨p,.head _,List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun x h => Nat.le_trans t (u x h)⟩⟩
      · exact ⟨y,.tail _ m,List.forall_mem_cons.mpr ⟨t,u⟩⟩
    have h : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ps
    exact ⟨p,by simp,by simp⟩

private theorem tiny {q : Point} :
    q ∈ (cells 3) ↔ q.1 ≤ 2 ∧ q.2 ≤ 2 := by rw [cells_mem];omega

variable {n : Nat} {f g : Field} {p q : Point} {D : Point → Prop}
variable (c : Canonical n f) (t : Tie n g) (k : (minus n g).length = (minus n f).length)

include c t k

private theorem no_box (w Q : Point) (m : q ∈ minus n g) (hq : Q ∈ cells 3)
    (e : put w Q = q) (low : 12 ≤ w.1 ∧ 12 ≤ w.2)
    (high : w.1+2 < n ∧ w.2+2 < n)
    (rest : ∀ x ∈ vac (Twin.sample w), Free n g (put w x))
    (pick : ∃ a ∈ vac (Twin.sample w), ∃ b ∈ vac (Twin.sample w),
      force (Twin.sample w) a b = true)
    (limit : Q ∉ vac (Twin.sample w) →
      mask (Twin.sample w) Q 1 1 = 0 ∨ around (mask (Twin.sample w) Q) ≤ 2) :
    False := by
  obtain ⟨a,ma,b,mb,h⟩ := pick
  simp only [force,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have far : ¬ sees (put w a) (put w b) := by
    have u := h.1
    unfold sees at u
    simp only [sees,put]
    omega
  have ne : put w a ≠ put w b := fun eq => far (by rw [eq];unfold sees;omega)
  obtain ⟨z,l,r,bad⟩ := Tie.precise c (cap c) t k (rest a ma) (rest b mb) ne
  have good : g z.1 z.2 = 1 ∧ around (window g n z.1 z.2) = 3 := by
    rcases bad with ⟨eq|eq,_⟩|u
    · exact False.elim (far (eq ▸ r))
    · rw [eq] at l
      exact False.elim (far (by unfold sees at *;omega))
    exact u
  have sa := tiny.mp (List.mem_filter.mp ma).1
  let y := (z.1+1-w.1,z.2+1-w.2)
  simp only [sees,put] at l r
  have v := h.2 y (cells_mem.mpr (by simp only [y];omega))
    (by simp only [y,sees,put];omega) (by simp only [y,sees,put];omega)
  have centre : z = put w (1,1) := by
    rcases v with mid|other
    · simp only [y,Prod.mk.injEq] at mid
      exact Prod.ext (by simp only [put];omega) (by simp only [put];omega)
    obtain ⟨p,mp,d⟩ := List.mem_map.mp other
    have off := (rest p mp).empty
    have eq : put w p = z := by
      simp only [y,put,Prod.mk.injEq] at d
      exact Prod.ext (by simp only [put];omega) (by simp only [put];omega)
    rw [eq] at off
    omega
  have occ := (holes_mem.mp m).2.2.1
  have neQ : Q ∉ vac (Twin.sample w) := by
    intro b
    have := (rest Q b).old
    rw [e] at this
    omega
  have bound (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
      window g n z.1 z.2 i j ≤ mask (Twin.sample w) Q i j := by
    simp only [window,pad,centre,put]
    rw [ite_eq_right (by omega),show w.1+1+i-1=w.1+i by omega,show w.2+1+j-1=w.2+j by omega]
    unfold mask
    split
    · rename_i u
      rcases u with u|u
      · subst Q
        subst q
        exact Nat.le_of_eq (holes_mem.mp m).2.2.2
      exact Nat.le_of_eq (rest _ u).empty
    exact bit t.ok (by omega) (by omega)
  have rim : around (window g n z.1 z.2) ≤ around (mask (Twin.sample w) Q) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact bound _ _ (by decide) (by decide)
  have one := bound 1 1 (by decide) (by decide)
  have cell : window g n z.1 z.2 1 1 = g z.1 z.2 := by
    have u : z.1 < n ∧ z.2 < n := by simp only [centre,put];omega
    unfold window pad
    rw [ite_eq_right (by omega)];rfl
  have := limit neQ
  omega

/-- A missing old site cannot lie within distance two of every
free site of a five-point cloud. -/
theorem four_near (m : q ∈ minus n g) (nearby : ∀ p, Free n g p → close p q) :
    count (cells n) (Free n g) ≤ 4 := by
  let X := select (cells n) (Free n g)
  let Y := q::X
  have nd : X.Nodup := select_nodup (cells_nodup n) _
  have free (x : Point) (h : x ∈ X) := (mem_select.mp h).2
  have nw (r : Point) (h : r ∈ Y) : NW n r := by
    rcases List.mem_cons.mp h with rfl|v
    · exact t.support r (List.mem_append.mpr (.inr m))
    exact (free r v).place
  have adj (a : Point) (h : a ∈ Y) (b : Point) (v : b ∈ Y) : close a b := by
    rcases List.mem_cons.mp h with rfl|u <;> rcases List.mem_cons.mp v with rfl|l
    · unfold close;omega
    · exact close_comm.mp (nearby _ (free _ l))
    · exact nearby _ (free _ u)
    exact Tie.close_free c (cap c) t k (free _ u) (free _ l)
  have pos : 0 < Y.length := Nat.succ_pos _
  obtain ⟨x,mx,a⟩ := bottom Y Prod.fst pos
  obtain ⟨y,my,b⟩ := bottom Y Prod.snd pos
  let w := (x.1,y.2)
  let lift := fun p : Point => (p.1-w.1,p.2-w.2)
  have lo := nw x mx
  have hi := nw y my
  unfold NW at lo hi
  have box (p : Point) (hp : p ∈ Y) : lift p ∈ cells 3 ∧ put w (lift p) = p := by
    have := a _ hp
    have := b _ hp
    have i := adj _ hp _ mx
    have j := adj _ hp _ my
    unfold close at i j
    rw [tiny]
    simp only [lift,put,w,Prod.ext_iff]
    omega
  have fits : X ⊆ (vac (Twin.sample w)).map (put w) := by
    intro p hp
    obtain ⟨i,j⟩ := box p (List.mem_cons_of_mem _ hp)
    have h := (free p hp).vacant.2.2
    refine List.mem_map.mpr ⟨lift p,List.mem_filter.mpr ⟨i,decide_eq_true ?_⟩,j⟩
    have := tiny.mp i
    simp only [Twin.sample]
    rw [ite_eq_left (by omega),
      show w.1+(6+(lift p).1)-6=(put w (lift p)).1 by simp only [put];omega,
      show w.2+(6+(lift p).2)-6=(put w (lift p)).2 by simp only [put];omega,j]
    exact h
  have law : verify true (Twin.sample w) = true := by
    by_cases u : x.1 ≤ y.2+4
    · exact Twin.lift verify checked true w lo.1.1 hi.2.1 u
    exact Twin.lift verify checked false w lo.1.1 hi.2.1 (show y.2+4 ≤ x.1 by omega)
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true] at law
  have le := nd.length_le_of_subset fits
  rw [List.length_map] at le
  change X.length ≤ 4
  apply Nat.le_of_not_gt
  intro five
  have rest : ∀ z ∈ vac (Twin.sample w), Free n g (put w z) := by
    intro z mz
    apply Classical.byContradiction
    intro no
    have fresh : put w z ∉ X := fun e => no (free _ e)
    have sub : put w z::X ⊆ (vac (Twin.sample w)).map (put w) := by
      intro p h
      rcases List.mem_cons.mp h with rfl|u
      · exact List.mem_map_of_mem mz
      exact fits u
    have h := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub
    rw [List.length_cons,List.length_map] at h
    omega
  have v := law.2.resolve_left (by omega)
  have q0 := box q List.mem_cons_self
  exact no_box c t k w (lift q) m q0.1 q0.2 ⟨lo.1.1,hi.2.1⟩
    (by simp only [w]; omega) rest v.1 (v.2 _ q0.1)

theorem Move.four (u : Move n g D (fun y => y=q)) : count (cells n) (Free n g) ≤ 4 := by
  obtain ⟨y,m,eq⟩ := count_pos.mp u.restores
  subst y
  exact four_near c t k m (u.common c t k)

omit t k in
/-- Every replacement of a paid request belongs to the same cloud
about the restored hole. The paid request itself counts as an option. -/
theorem pair_four (m : q ∈ minus n f)
    (ok : legal n (undo n f D (fun y => y=q))) (small : count (plus n f) D ≤ 2)
    (mp : p ∈ plus n f) (dp : D p) :
    count (cells n) (Free n (drop n f p)) ≤ 4 :=
  four_near c (drop_tie c mp) (drop_del _ _ _) (drop_minus.mpr m)
    (fun _ h => (pair_barrier c m ok small mp dp h).2.1)

omit t k in
theorem two_restricted :
    2 ≤ count (plus n f) (fun p => count (cells n) (Free n (drop n f p)) ≤ 4) := by
  obtain ⟨q,m,B,s,h⟩ := Twin.two c.large (g:=f) ⟨c.ok,c.support⟩
    (by have := size c; have := Split.fifteen c;omega)
  rw [← (pair_tie c m h s).1]
  exact count_mono (fun p a b => pair_four c m h s a b)

end GuardStrips.SquareHall.RigidCut.Cost
