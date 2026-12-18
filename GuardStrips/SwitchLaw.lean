import GuardStrips.SwitchModel

/-! A switch replaces three columns of F E F by three rows 101.
Both adjacent pairs of H rows have an occupant in the central column.
The changed cells have radius one. Every affected test has radius two,
and its inputs lie in a single radius-three box. Other switches cannot
change any of the cells in this box. -/
namespace GuardStrips.Arms.Switch
open Rings
open Band (blocks)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def base (u v : Nat) := Diagonal.stripe (v+3) (u+1)
private def toggled (u v : Nat) : Nat :=
  if (u=3 ∧ (v+1=3 ∨ v=4)) ∨ (v=3 ∧ (u+1=3 ∨ u=4)) then
    1 - base u v else base u v

private theorem template (u v : Nat) (hu : 1 ≤ u) (hu' : u ≤ 5) (hv : 1 ≤ v) (hv' : v ≤ 5) :
    test 8 (window toggled 7 u v) := by
  have check : (List.range 5).all (fun i => (List.range 5).all fun j =>
      decide (test 8 (window toggled 7 (i+1) (j+1)))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  specialize check (u-1) (by omega) (v-1) (by omega)
  rwa [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv] at check

variable {m a b n i j : Nat}

private theorem hit_iff (s : Choice) (ha : a<m) (hb : b<m)
    (ix : X m b ≤ i+3) (xi : i ≤ X m b+3) (jy : Y a ≤ j+3) (yj : j ≤ Y a+3) :
    hit m s i j ↔ s a b=true ∧ flip (X m b) (Y a) i j := by
  constructor
  · rintro ⟨c,d,_,_,on,f⟩
    have dist : c=a ∧ d=b := by
      unfold flip X Y at f
      unfold X at ix xi
      unfold Y at jy yj
      omega
    rw [← dist.1, ← dist.2]
    exact ⟨on,f⟩
  · exact fun h => ⟨a,b,ha,hb,h.1,h.2⟩

private theorem base_eq (hn : 20*m+60 ≤ n) (ha : a<m) (hb : b<m)
    (ix : X m b ≤ i+3) (xi : i ≤ X m b+3) (jy : Y a ≤ j+3) (yj : j ≤ Y a+3) :
    BandRepair.repaired n i j = base (i+3-X m b) (j+3-Y a) := by
  unfold X at ix xi
  unfold Y at jy yj
  have q : BandRepair.repaired n i j = Diagonal.stripe j i :=
    Witness.matches_plan n (by omega) false false j i (by unfold blocks; omega)
      (by omega) (by omega)
  rw [q]
  unfold base X Y
  exact Witness.stripe_eq (by omega) (by omega)

private theorem box_eq (hn : 20*m+60 ≤ n) (s : Choice) (ha : a<m) (hb : b<m) (on : s a b=true)
    (ix : X m b ≤ i+3) (xi : i ≤ X m b+3) (jy : Y a ≤ j+3) (yj : j ≤ Y a+3) :
    board n m s i j = toggled (i+3-X m b) (j+3-Y a) := by
  classical
  have e := hit_iff s ha hb ix xi jy yj
  unfold board toggled
  rw [base_eq hn ha hb ix xi jy yj]
  unfold flip at e
  split <;> split <;> first | rfl | grind

theorem occupied_at (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice)
    (a b : Nat) (ha : a<m) (hb : b<m) :
    board n m s (X m b+1) (Y a) = (s a b).toNat := by
  have e : hit m s (X m b+1) (Y a) ↔ s a b=true := by
    rw [hit_iff s ha hb (by omega) (by omega) (by omega) (by omega)]
    simp [flip]
  have val := base_eq (i:=X m b+1) (j:=Y a) hn ha hb (by omega) (by omega) (by omega) (by omega)
  rw [show X m b+1+3-X m b=4 by omega, show Y a+3-Y a=3 by omega] at val
  unfold board
  cases he : s a b
  · rw [ite_eq_right (by simp [e,he]),val]; rfl
  · rw [ite_eq_left (e.mpr he),val]; rfl

theorem board_legal (n m : Nat) (hn : 20*m+60 ≤ n) (s : Choice) :
    legal n (board n m s) := by
  intro i j hi hj
  have centre (f : Field) : window f n i j 1 1 = f i j := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  suffices good : test (degree true n i j) (window (board n m s) n i j) by
    unfold test at good
    rw [centre] at good
    exact good
  by_cases near : ∃ a b, a<m ∧ b<m ∧ s a b=true ∧
      X m b ≤ i+2 ∧ i ≤ X m b+2 ∧ Y a ≤ j+2 ∧ j ≤ Y a+2
  · obtain ⟨a,b,ha,hb,on,ix,xi,jy,yj⟩ := near
    have bounds : 1 ≤ i ∧ i+1<n ∧ 1 ≤ j ∧ j+1<n := by
      unfold X at ix xi
      unfold Y at jy yj
      omega
    apply test_transfer _ _ (template (i+3-X m b) (j+3-Y a) (by omega) (by omega) (by omega) (by omega))
    · simp [degree, span,show i≠0 by omega,show j≠0 by omega,
        show i+1<n by omega,show j+1<n by omega]
    · intro u v hu hv
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
          box_eq hn s ha hb on (by omega) (by omega) (by omega) (by omega)]
      congr 1 <;> omega
  have old : test (degree true n i j) (window (BandRepair.repaired n) n i j) := by
    unfold test
    rw [centre]
    exact BandRepair.repaired_legal n (by omega) i j hi hj
  refine test_transfer rfl ?_ old
  intro u v hu hv
  unfold window pad
  split
  · rfl
  have absent : ¬hit m s (i+u-1) (j+v-1) := by
    rintro ⟨a,b,ha,hb,on,h⟩
    unfold flip at h
    exact near ⟨a,b,ha,hb,on,by omega⟩
  unfold board
  rw [ite_eq_right absent]

end GuardStrips.Arms.Switch
