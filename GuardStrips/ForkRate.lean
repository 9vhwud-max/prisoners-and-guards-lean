import GuardStrips.ForkTree
import GuardStrips.ClusterExtension
import GuardStrips.ClusterSixTest
import GuardStrips.DrainRate

/-! # Iterated fork budget and its square asymptotic consequence -/
namespace GuardStrips.SquareHall.RigidCut.ForkLocal
open Hall Rings Fork Wing DrainBoard Bridge Arms
set_option maxHeartbeats 1000000
variable {n : Nat} {f : Field}

def Easy (n : Nat) (s : Point → Prop) :=
  (∀ p, s p → Hearth.mid n p) ∨ (∀ p, s p → belt n p) ∨ (∀ p, s p → DrainBoard.outer n p)

def Leaf (n : Nat) (f : Field) :=
  (requests n f).length ≤ 6 ∨ Easy n (fun p => p ∈ requests n f)

theorem leaf (hn : 20≤n) (ok : legal n f) (u : Leaf n f) : gap n f ≤ 0 := by
  have h : Condition (requests n f) (minus n f) (Active n f) 0 := by
    have transfer (S : Point → Prop)
        (b : ∀ p, p ∈ requests n f → S p)
        (a : Condition (select (requests n f) S) (minus n f) (Active n f) 0) :
        Condition (requests n f) (minus n f) (Active n f) 0 := by
      classical
      have e : select (requests n f) S = requests n f :=
        List.filter_eq_self.mpr (fun p m => decide_eq_true (b p m))
      rwa [e] at a
    obtain ⟨x,y,z⟩ := separate hn ok (R:=Active n f) (fun _ _ e => e.1)
    rcases u with t|l|l|l
    · intro Q
      rw [Nat.add_zero]
      exact Cluster.six_cut Cluster.certified_six hn ok (Nat.le_trans (count_le _ _) t)
    · exact transfer _ l x
    · exact transfer _ l y
    exact transfer _ l z
  apply defect_le_iff.mpr
  intro Q
  refine Nat.le_trans (h Q) (Nat.add_le_add_right (count_mono ?_) _)
  rintro _ _ ⟨p,m,t,e⟩
  exact ⟨p,m,t,active_close e⟩

/-- Even a nonminimal square must pass this test if its regular defect
is positive. The two children can be in different sectors. -/
theorem binary (hn : 20≤n) (a : Cut n f) (X : Point → Prop)
    {P : Bool → Point → Point → Prop} (pr : Projection a P)
    (l : ∀ j, count (requests n f) (fun p => a.side p = j) ≤ 6 ∨
      Easy n (fun p => p ∈ requests n f ∧ a.side p = j))
    (bad : cost a X < gap n f) : ∃ q, pool a q ∧ ¬X q ∧ Split (restrict X P) q := by
  by_cases k : ∃ q, Split (restrict X P) q
  · obtain ⟨q,s⟩ := k
    obtain ⟨r,e⟩ := s.1.origin (by simp)
    exact ⟨q,(geometry a (pr.localPair _ _ _ e.1)).1,e.2.1,s⟩
  obtain ⟨g,v⟩ := assign a X pr (fun q h => k ⟨q,h⟩)
  have b (j) : gap n (child a X g j) ≤ 0 := by
    apply leaf hn (v j)
    have e := child_request a X g j
    rcases l j with h|h
    · left
      exact Nat.le_trans ((select_nodup (extras_nodup _ _ _) _).length_le_of_subset
        (fun p m => mem_select.mpr ((e p).mp m))) h
    right
    simp only [e]
    exact h
  have := b true
  have := b false
  have := charge a X g
  omega

inductive Tree (n : Nat) : Field → Nat → Prop where
  | done {f : Field} : legal n f → Leaf n f → Tree n f 0
  | fork {f : Field} (a : Cut n f) (X : Point → Prop) (g : Point → Bool) {b d : Nat} :
      Tree n (child a X g true) b → Tree n (child a X g false) d → Tree n f (cost a X + b + d)

theorem tree_bound (hn : 20≤n) {b} (t : Tree n f b) : Bridge.debt n f ≤ b := by
  induction t with
  | done v l => exact leaf hn v l
  | fork a X g _ _ i j => exact Nat.le_trans (charge a X g) (Nat.add_le_add (Nat.add_le_add_left i _) j)

theorem area_tree (hn : 20≤n) (ok : legal n f) {b} (t : Tree n f b) :
    (total n f - (total n (reference n) + b + 10920))^2 ≤ 9984*exterior n f := by
  have := tree_bound hn t
  refine Nat.le_trans ?_ (area hn ok)
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem fifth_tree (F : Nat → Field) (h : Near F) (a : SmallArea (fun n => exterior n (F n)))
    {b : Nat → Nat} (v : Small b) (t : ∀ n, 20≤n → Tree n (F n) (b n)) :
    Fifth Digits.square := by
  apply (near_iff F h a).mpr
  apply small_dom v 0 1
  intro n hn
  simpa using tree_bound hn (t n hn)

end GuardStrips.SquareHall.RigidCut.ForkLocal
