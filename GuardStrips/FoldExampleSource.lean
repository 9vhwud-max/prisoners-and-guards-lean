import GuardStrips.FoldExampleData
import GuardStrips.FoldLaw

/-! # Meaning of the ordinary-board checks and the explicit matchings -/
namespace GuardStrips.SquareHall.RigidCut.FoldExample
open Rings Wing Hall
set_option maxHeartbeats 1600000

structure Source (e : Example) : Prop where
  legal : Rings.legal 120 (board e)
  add : plus 120 (board e) = e.A
  del : minus 120 (board e) = e.D
  req : requests 120 (board e) = e.A
  nw : ∀ p ∈ changeSet 120 (board e) (reference 120), NW 120 p
  active : ∀ q ∈ e.D, near e.A (Active 120 (board e)) (fun _ => True) q
  clash : e.shallow ∈ e.A ∧ e.deep ∈ e.A ∧ TraceHall.clash 120 e.deep e.shallow
  unique : (e.A.map key).Nodup
  member : e.drop ∈ e.A
  overload : 1 ≤ e.centre.1 ∧ 1 ≤ e.centre.2 ∧
    lift e.A e.D e.centre.1 e.centre.2 = 1 ∧
      around (view (lift e.A e.D) e.centre.1 e.centre.2) = 5
  repair : Safe (keep e [e.drop]) e.D

variable {e : Example}

theorem source (h : verify e = true) : Source e := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨valid,⟨add,del⟩⟩,nw⟩,act⟩,⟨s,d,cl⟩⟩,⟨u,m⟩⟩,ov⟩,fix⟩ := h
  have ok : legal 120 (board e) := by
    intro x y hx hy
    have a := valid (x,y) (cells_mem.mpr ⟨hx,hy⟩)
    have j : window (board e) 120 x y 1 1 = board e x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    simpa only [test,j] using a
  have support : ∀ p ∈ changeSet 120 (board e) (reference 120), NW 120 p := by
    change ∀ p ∈ plus 120 (board e) ++ minus 120 (board e), NW 120 p
    rw [add,del]
    exact nw
  have req : requests 120 (board e) = e.A := by
    classical
    rw [← add]
    unfold requests select
    apply List.filter_eq_self.mpr
    exact fun p hp => decide_eq_true ((Normal.NW_interior ok support).add _ hp)
  refine ⟨ok,add,del,req,support,?_,⟨s,d,cl.1,1,by decide,cl.2⟩,u,m,ov,safe_of_check fix⟩
  intro q mq
  obtain ⟨p,mp,z,_,w⟩ := act q mq
  exact ⟨p,mp,trivial,z,w⟩

theorem Source.neighbours (s : Source e) :
    count (minus 120 (board e))
      (near (requests 120 (board e)) (Active 120 (board e)) (fun _ => True)) = e.D.length := by
  rw [s.del,s.req,count_congr (q:=fun _ => True)
    (fun q m => iff_true_intro (s.active q m)),count_true]

theorem Source.marks (s : Source e) :
    count (requests 120 (board e)) (Bridge.marked 120) = (e.A.filter readMark).length := by
  rw [s.req]
  unfold count select
  apply congrArg List.length
  apply List.filter_congr
  intro p _
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,readMark,decide_eq_true_eq]
  rfl

/-- The image list is in the same order as the request list. -/
def mate (e : Example) (M : List Point) (p : Point) : Point :=
  M[e.A.idxOf p]?.getD (0,0)

def matchTest (e : Example) (M : List Point) :=
  e.A.all fun p =>
    let q := mate e M p
    decide (q ∈ e.D) && ((Probe.box q 1).any fun z => decide (witness e p q z)) &&
      e.A.all fun w => decide (mate e M w = q → w=p)

def Matched (e : Example) :=
  Nonempty (Matching (requests 120 (board e)) (minus 120 (board e)) (Active 120 (board e)) 0)

theorem Source.matched (s : Source e) {M : List Point} (h : matchTest e M = true) :
    Matched e := by
  simp only [matchTest,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Matched
  rw [s.req,s.del]
  refine ⟨⟨fun p => some (mate e M p),?_,?_,?_⟩⟩
  · intro p m y u
    obtain rfl := Option.some.inj u
    obtain ⟨⟨mq,z,_,w⟩,_⟩ := h p m
    exact ⟨mq,z,w⟩
  · intro p m v mv y a b
    exact (h v mv).2 p m (Option.some.inj (a.trans b.symm))
  · simp [count,select]

theorem matchings : Matched small ∧ Matched marked ∧ Matched paid := by
  refine ⟨(source certificates.1).matched (M:=small.D) ?_,
    (source certificates.2.1).matched (M:=[(15,20),(17,20),(30,20),(30,22),(25,26),
      (26,23),(28,23),(29,25),(28,25),(27,26)]) ?_,
    (source certificates.2.2).matched (M:=[(14,14),(24,24)]) ?_⟩ <;> native_decide

end GuardStrips.SquareHall.RigidCut.FoldExample
