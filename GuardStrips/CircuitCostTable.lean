import GuardStrips.CircuitCost
import GuardStrips.FrostSolo
import GuardStrips.RigidCutProbe

/-! # A three-request cover for the earliest deleted site

Work in a 9 by 9 template sample, centred at (4,4). All earlier
occupied template sites, in (x+y,x) order, are fixed. Inserting any
actual request alone over this partial background must still pass.
Every subset of the remaining candidates admits a cover of size three.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost.Front
open Rings Hall
set_option maxHeartbeats 1800000

def o : Point := (4,4)

def before (a b : Point) :=
  a.1+a.2 < b.1+b.2 ∨ (a.1+a.2=b.1+b.2 ∧ a.1<b.1)

instance (a b : Point) : Decidable (before a b) := by
  unfold before
  infer_instance

def sample (a : Point) : Field := fun x y =>
  if x≤8 ∧ y≤8 then template (a.1+x-4) (a.2+y-4) else 0

def forced (v : Field) (p : Point) : Field := fun x y =>
  if (x,y)=p then 1 else if before (x,y) o then v x y else 0

def possible (v : Field) :=
  (Probe.box o 2).filter fun p => decide (v p.1 p.2=0) && Probe.pass (forced v p) p

def parts : List Point → List (List Point)
  | [] => [[]]
  | a::xs => let t := parts xs; t ++ t.map (a :: ·)

def near1 (a b : Point) := decide
  (a.1≤b.1+1 ∧ b.1≤a.1+1 ∧ a.2≤b.2+1 ∧ b.2≤a.2+1)

def covers (X D : List Point) : Bool :=
  decide (D.length ≤ 3) &&
  X.all fun p => decide (p ∈ D) ||
    (!near1 o p && ((Probe.box o 1).all fun z =>
      !near1 z p || D.any (near1 z)))

def good (v : Field) : Bool :=
  decide (v 4 4 ≠ 1) || ((parts (possible v)).all fun X => (parts X).any (covers X))

private theorem checked : ∀ i : Fin 10, ∀ j : Fin 15,
    good (sample (10+i.val,10+i.val+j.val)) = true ∧
    good (sample (10+i.val+j.val,10+i.val)) = true := by native_decide

private theorem far (a b c : Nat) (h : a+5≤b) (l : a+5≤c) (e : b%2=c%2) :
    template a b = template a c ∧ template b a = template c a := by
  have sb : Diagonal.stripe a b = Diagonal.stripe a c := by
    unfold Diagonal.stripe
    split
    · rfl
    split
    · rfl
    omega
  exact ⟨by rw [Wing.left_stripe a b (by omega),Wing.left_stripe a c (by omega),sb],
    by rw [Wing.right_stripe b a (by omega),Wing.right_stripe c a (by omega),sb]⟩

private theorem pair (x d : Nat) (lo : 12 ≤ x) :
    good (sample (x,x+d)) = true ∧ good (sample (x+d,x)) = true := by
  let a := 10+x%10
  let b := if d≤12 then d else 13+(d+1)%2
  let k := x/10-1
  have eq (i j : Nat) (hi : i≤8) (hj : j≤8) :
      template (x+i-4) (x+d+j-4) = template (a+i-4) (a+b+j-4) ∧
      template (x+d+j-4) (x+i-4) = template (a+b+j-4) (a+i-4) := by
    have e : x=a+10*k := by unfold a k;omega
    rw [show x+i-4=a+i-4+10*k by unfold a at *;omega,
      show x+d+j-4=a+d+j-4+10*k by unfold a at *;omega,template_period,template_period]
    unfold b
    split
    · exact ⟨rfl,rfl⟩
    exact far _ _ _ (by omega) (by omega) (by omega)
  have l : sample (x,x+d) = sample (a,a+b) := by
    funext i j
    simp only [sample]
    split
    · rename_i h
      exact (eq i j h.1 h.2).1
    rfl
  have r : sample (x+d,x) = sample (a+b,a) := by
    funext i j
    simp only [sample]
    split
    · rename_i h
      exact (eq j i h.2 h.1).2
    rfl
  rw [l,r]
  exact checked ⟨x%10,by omega⟩ ⟨b,by unfold b;split <;> omega⟩

theorem valid (p : Point) (h : 12≤p.1) (k : 12≤p.2) :
    good (sample p) = true := by
  obtain ⟨x,y⟩ := p
  rcases Nat.le_total x y with u|u
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    exact (pair x d h).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
  exact (pair y d k).2

theorem part_sub {xs ys : List Point} (m : ys ∈ parts xs) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil => simp [parts] at m; simp [m]
  | cons a xs ih =>
    rcases List.mem_append.mp m with t|t
    · exact fun _ u => List.mem_cons_of_mem _ (ih t u)
    obtain ⟨l,k,rfl⟩ := List.mem_map.mp t
    exact List.cons_subset_cons a (ih k)

theorem part_filter (xs : List Point) (b : Point → Bool) : xs.filter b ∈ parts xs := by
  induction xs with
  | nil => simp [parts]
  | cons a xs ih =>
    rw [List.filter_cons]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    exact List.mem_append.mpr (.inl ih)

theorem near_eq {p q : Point} : near1 p q = true ↔ sees p q := by
  simp only [near1,decide_eq_true_eq,sees]

end GuardStrips.SquareHall.RigidCut.Cost.Front
