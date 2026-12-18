import GuardStrips.LayerModel
import GuardStrips.FoldExample

/-! # A forced chain of three deletion resources

Each pair of consecutive additions needs the corresponding hole, even
if that addition is the only one retained and every other available
hole is used. The endpoints, on the other hand, cannot be retained
together even if *all* holes are used. This is a constraint on the
method, not a disproof of the Hall property of the original board.
-/
namespace GuardStrips.SquareHall.Layer.Chain
open Rings Hall RigidCut RigidCut.FoldExample
set_option maxHeartbeats 1800000

def A : List Point := [(18,16),(21,18),(23,21),(26,24)]
def H : List Point :=
  [(19,16),(17,17),(22,18),(20,19),(22,19),(22,22),(24,22),(27,23),(25,25)]
def pins : List Point := [(19,16),(22,19),(24,22)]
def middle : List Point := [(21,18),(26,24)]
def chain : Example := ⟨A,H,(17,15),(18,16),(18,16),(26,24)⟩

private def front := A.take 3
private def back := A.drop 1
private def singles : List Point := [(17,17),(20,19),(22,22),(25,25)]
private def bonus : List Point := [(22,18),(27,23)]

private instance (z p : Point) : Decidable (Fold.sees z p) := by
  unfold Fold.sees
  infer_instance

private instance (z : Point) (g : Field) : Decidable (Fold.check g z) := by
  unfold Fold.check
  infer_instance

def jam (u q : Point) :=
  (Probe.box u 1).any fun z => decide
    (Fold.sees z u ∧ ¬Fold.check (image ⟨[u],H.erase q⟩) z)

private def pair (u q z : Point) :=
  decide (Fold.sees z u ∧ ¬Fold.check (image ⟨[u,q],chain.D⟩) z)

private theorem checked : verify chain = true ∧
    matchTest chain singles = true ∧
    (chain.A.filter readMark).length = 4 ∧
    (chain.D.filter (repeated chain.D)).length = 0 ∧
    (front.zip pins).all (fun p => jam p.1 p.2) = true ∧
    (back.zip pins).all (fun p => jam p.1 p.2) = true ∧
    pair (18,16) (26,24) (17,15) = true := by native_decide

private theorem extras : (A.zip singles).all (fun p => jam p.1 p.2) = true ∧
    (middle.zip bonus).all (fun p => jam p.1 p.2) = true := by native_decide

theorem original : Source chain := source checked.1

theorem result : RigidCut.FoldExample.Result chain 4 9 4 0 := by
  have k : ∃ p ∈ chain.A, Fold.sees chain.centre p :=
    ⟨(18,16),by decide,by unfold Fold.sees;decide⟩
  exact ⟨original,original.matched checked.2.1,by rw [original.req];rfl,
    original.neighbours,original.marks.trans checked.2.2.1,
    original.credit.trans checked.2.2.2.1,original.uniq,
    fun _ => original.necessary k,original.restore⟩

variable {b : Sheet} {p q z : Point}

theorem compare {a : Sheet} (h : Sound b) (m : p ∈ b.add) (s : Fold.sees z p)
    (plus : a.add ⊆ b.add) (minus : b.del ⊆ a.del) : Fold.check (image a) z := by
  have le (x y : Nat) : image a x y ≤ image b x y := by
    have l : Fold.phase (x,y) ∈ a.add.map Fold.phase → Fold.phase (x,y) ∈ b.add.map Fold.phase := by
      intro l
      obtain ⟨u,k,e⟩ := List.mem_map.mp l
      exact List.mem_map.mpr ⟨u,plus k,e⟩
    have r : Fold.phase (x,y) ∈ b.del.map Fold.phase → Fold.phase (x,y) ∈ a.del.map Fold.phase := by
      intro r
      obtain ⟨u,k,e⟩ := List.mem_map.mp r
      exact List.mem_map.mpr ⟨u,minus k,e⟩
    have := (Fold.Strip.template_law 0).bin x y
    unfold image
    split
    · rename_i e
      rw [ite_eq_left (l e)]
      exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    rename_i n
    rw [ite_eq_right (mt r n)]
    split <;> omega
  have g := h.2 p m z s
  have around_le :
      around (fun i j => image a (z.1+i-1) (z.2+j-1)) ≤
      around (fun i j => image b (z.1+i-1) (z.2+j-1)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _
  have := le z.1 z.2
  simp only [Fold.check,test,Nat.add_sub_cancel] at g ⊢
  omega

theorem forced (h : Sound b) (u : Uses A H b)
    (j : jam p q = true) (m : p ∈ b.add) : q ∈ b.del := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,_,t⟩ := List.any_eq_true.mp j
  obtain ⟨s,d⟩ := of_decide_eq_true t
  apply d
  exact compare h m s
    (fun w v => (show w=p from List.mem_singleton.mp v).symm ▸ m)
    (fun w v => (List.mem_erase_of_ne (show w ≠ q from fun e => no (e ▸ v))).mpr (u.2 v))

theorem exclusive (h : Sound b) (u : Uses A H b)
    (a : (18,16) ∈ b.add) (r : (26,24) ∈ b.add) : False := by
  have t := checked.2.2.2.2.2.2
  unfold pair at t
  obtain ⟨s,d⟩ := of_decide_eq_true t
  apply d
  refine compare h a s ?_ u.2
  intro p m
  change p ∈ [(18,16),(26,24)] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> assumption

private theorem pay (u : Uses A H b) (h : Sound b) {X Y : List Point}
    (len : X.length = Y.length)
    (test : (X.zip Y).all (fun v => jam v.1 v.2) = true) :
    count X (fun x => x ∈ b.add) ≤ count Y (fun y => y ∈ b.del) := by
  induction X generalizing Y with
  | nil => simp
  | cons p X ih =>
    cases Y with
    | nil => simp at len
    | cons q Y =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at test
      have := ih (Y:=Y) (by simpa using len) test.2
      rw [count_cons,count_cons]
      by_cases m : p ∈ b.add
      · simp only [m,forced h u test.1 m,ite_true]; omega
      · simp only [m,ite_false]; omega

private theorem transfer {X Y : List Point} {P : Point → Prop} (nd : X.Nodup)
    (sub : ∀ x ∈ X, P x) : count X (fun x => x ∈ Y) ≤ count Y P := by
  apply (select_nodup nd _).length_le_of_subset
  intro x m
  obtain ⟨a,d⟩ := mem_select.mp m
  exact mem_select.mpr ⟨d,sub x a⟩

private theorem once (h : Sound b) : b.add.Nodup := by
  unfold List.Nodup
  exact List.Pairwise.of_map (S:=fun x y => x ≠ y) Fold.phase
    (fun _ _ ne eq => ne (congrArg Fold.phase eq)) h.1

private theorem cover {X : List Point} (h : Sound b) (u : b.add ⊆ X) :
    b.add.length ≤ count X (fun x => x ∈ b.add) := by
  apply (once h).length_le_of_subset
  intro x m
  exact mem_select.mpr ⟨u m,m⟩

/-- No safe sheet can use both endpoints, so assign each addition to
its pin on the side facing an absent endpoint. -/
theorem bound (b : Sheet) (use : Uses A H b) (ok : Sound b) :
    b.add.length ≤ count b.del (fun p => p ∈ pins) := by
  apply Nat.le_trans _ (transfer (X:=pins) (by decide) (fun _ m => m))
  by_cases a : (18,16) ∈ b.add
  · apply Nat.le_trans _ (pay use ok (X:=front) (Y:=pins) rfl checked.2.2.2.2.1)
    apply cover ok
    intro p m
    have mem : p ∈ front ++ [(26,24)] := use.1 m
    rcases List.mem_append.mp mem with e|e
    · exact e
    · exact False.elim (exclusive ok use a ((List.mem_singleton.mp e) ▸ m))
  · apply Nat.le_trans _ (pay use ok (X:=back) (Y:=pins) rfl checked.2.2.2.2.2.1)
    apply cover ok
    intro p m
    have mem : p ∈ (18,16)::back := use.1 m
    exact (List.mem_cons.mp mem).resolve_left (fun e => a (e ▸ m))

private theorem debit : ∀ x ∈ singles ++ bonus, x ∉ pins := by decide

/-- Even if a hole may be used on multiple sheets, at least one pin per
addition and every private obligation must be paid for on that sheet. -/
theorem pooled (b : Sheet) (use : Uses A H b) (ok : Sound b) :
    b.add.length + count b.add (fun p => p ∈ middle) + b.add.length ≤ b.del.length := by
  have one := Nat.le_trans (cover ok use.1) (pay use ok (X:=A) (Y:=singles) rfl extras.1)
  have two := Nat.le_trans
    (transfer (X:=b.add) (Y:=middle) (P:=fun x => x ∈ b.add)
      (once ok) (fun _ m => m)) (pay use ok (X:=middle) (Y:=bonus) rfl extras.2)
  have cp := transfer (Y:=b.del) (by decide) debit
  have app (p : Point → Prop) :
      count (singles ++ bonus) p = count singles p + count bonus p := by
    simp only [count,select,List.filter_append,List.length_append]
  rw [app] at cp
  have := bound b use ok
  have := count_complement b.del (fun p => p ∈ pins)
  omega

theorem sizes : A.length = 4 ∧ count H (fun p => p ∈ pins) = 3 := by
  constructor
  · rfl
  · unfold H
    simp only [count_cons,count_nil]
    decide

private def first : Sheet := ⟨front,H.take 7⟩
private def last : Sheet := ⟨[(26,24)],[(24,22),(25,25),(27,23)]⟩

private def approved (b : Sheet) : Bool :=
  decide ((b.add.map Fold.phase).Nodup) &&
    (b.add.all fun p => decide (p ∈ A ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) &&
      ((Probe.box p 1).all fun z => decide (Fold.check (image b) z))) &&
    b.del.all fun q => decide (q ∈ H)

private theorem valid (h : approved b = true) : Uses A H b ∧ Sound b := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨⟨fun _ m => (h.1.2 _ m).1.1,fun _ m => h.2 _ m⟩,h.1.1,by
    intro p m z s
    have v := h.1.2 p m
    apply v.2
    exact (Probe.box_iff v.1.2).mpr (by unfold Probe.within; unfold Fold.sees at s; omega)⟩

theorem attain : ∃ bs : List Sheet, (bs.flatMap Sheet.add).Perm A ∧
    (∀ b ∈ bs, Uses A H b ∧ Sound b) ∧ (bs.flatMap Sheet.del).length = 10 := by
  have h : approved first = true ∧ approved last = true := by native_decide
  refine ⟨[first,last],List.Perm.refl _,?_,rfl⟩
  intro b m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact valid h.1
  · exact valid h.2

end GuardStrips.SquareHall.Layer.Chain
