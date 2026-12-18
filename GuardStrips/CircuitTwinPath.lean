import GuardStrips.CircuitTwinScan
import GuardStrips.CircuitTwinLegal

/-! # Every real local occupancy has a branch

Only additions to a partial field are used. Its pointwise lower bound
and the actual window tests justify pruning. At the end all inspected
cells agree with the real field, including ones left at zero. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000

def Fits (a b : Field) := ∀ i j, a i j ≤ b i j

def Knows (a b : Field) (xs : List Point) := ∀ p ∈ xs, a p.1 p.2 = b p.1 p.2

def Sites (xs : List Point) := ∀ p ∈ xs, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ≤ 10 ∧ p.2 ≤ 10

variable {n : Nat} {g : Field} {q p : Point} {a b : Field} {xs : List Point}

theorem pass_mono (h : Probe.pass a p = true)
    (smaller : ∀ r, close p r → b r.1 r.2 ≤ a r.1 r.2) :
    Probe.pass b p = true := by
  simp only [Probe.pass,List.all_eq_true,decide_eq_true_eq] at h ⊢
  intro z m
  have s : close p z := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    have := cells_mem.mp mu
    simp only [close];omega
  have v := h z m
  have t := smaller _ s
  have u (x y : Nat) (l : x≤2) (r : y≤2) :
      b (z.1+x-1) (z.2+y-1) ≤ a (z.1+x-1) (z.2+y-1) := by
    obtain ⟨w,mw,eq⟩ := List.mem_map.mp m
    have := cells_mem.mp mw
    subst z
    exact smaller (_,_) (by simp only [close];omega)
  have d : around (fun i j => b (z.1+i-1) (z.2+j-1)) ≤
      around (fun i j => a (z.1+i-1) (z.2+j-1)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact u _ _ (by decide) (by decide)
  omega

theorem completion (hn : 20≤n) (e : Edit n g) (m : q ∈ minus n g)
    (K : Field → Bool) (range : Sites xs) (lo : Fits a (actual n g q))
    (h : casesOnSites K xs a = true) :
    ∃ b, Fits a b ∧ Fits b (actual n g q) ∧ Knows b (actual n g q) xs ∧ K b = true := by
  induction xs generalizing a with
  | nil => exact ⟨a,fun _ _ => Nat.le_refl _,lo,by simp [Knows],h⟩
  | cons p ps ih =>
    have t := range p List.mem_cons_self
    have sub : Sites ps := fun r v => range r (List.mem_cons_of_mem p v)
    have u := lo p.1 p.2
    rw [casesOnSites,Bool.and_eq_true] at h
    by_cases eq : a p.1 p.2 = actual n g q p.1 p.2
    · obtain ⟨b,l,v,d,k⟩ := ih sub lo h.1
      refine ⟨b,l,v,?_,k⟩
      intro x mx
      rcases List.mem_cons.mp mx with rfl|y
      · exact Nat.le_antisymm (v _ _) (Nat.le_trans (Nat.le_of_eq eq.symm) (l _ _))
      exact d _ y
    have bin := binary hn e q p.1 p.2
    have z : a p.1 p.2 = 0 := by omega
    have on : actual n g q p.1 p.2 = 1 := by omega
    have step : Fits (occupy a p) (actual n g q) := by
      intro i j
      unfold occupy
      split
      · rename_i hx
        subst p
        exact Nat.le_of_eq on.symm
      exact lo _ _
    have chk := pass_mono (b:=occupy a p)
      (passes hn e m p ⟨t.1,t.2.1⟩ t.2.2) (fun _ _ => step _ _)
    have hh := h.2
    simp [z,chk] at hh
    obtain ⟨b,l,v,d,k⟩ := ih sub step hh
    refine ⟨b,?_,v,?_,k⟩
    · intro i j
      apply Nat.le_trans _ (l i j)
      unfold occupy
      split
      · rename_i hx
        subst p
        exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
      exact Nat.le_refl _
    intro x mx
    rcases List.mem_cons.mp mx with hx|y
    · subst x
      have w := l p.1 p.2
      simp only [occupy,Prod.eta,ite_true] at w
      have := v p.1 p.2
      omega
    exact d _ y

theorem certificate {test : List Point → Bool} (h : cheap xs test = true) :
    ∃ D, D ⊆ xs ∧ D.length ≤ 2 ∧ test D = true := by
  simp only [cheap,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with empty|⟨p,m,u|⟨r,l,d⟩⟩
  · exact ⟨[],by simp,by decide,empty⟩
  · exact ⟨[p],by simp [m],by simp,u⟩
  exact ⟨[p,r],by simp [m,l],by simp,d⟩

theorem inside {p : Point} (h : p ∈ Probe.box o 2) :
    4 ≤ p.1 ∧ 4 ≤ p.2 ∧ p.1 ≤ 8 ∧ p.2 ≤ 8 := by
  have t := (Probe.box_iff (by decide : 2 ≤ o.1 ∧ 2 ≤ o.2)).mp h
  simp only [Probe.within,o] at t
  omega

theorem range_near (h : p ∈ Probe.box o 2) : Sites (Probe.box p 2) := by
  intro r m
  have t := inside h
  have := (Probe.box_iff (by omega)).mp m
  unfold Probe.within at this
  omega

theorem centre (q : Point) : pos q o = q := by simp [pos,o]

theorem core : o ∈ Probe.box o 2 := by decide

theorem base {left : Bool} (_hn : 20≤n) (e : Edit n g) (m : First left n g q) :
    Fits (background left (sample q)) (actual n g q) := by
  have a := e.support _ (List.mem_append.mpr (.inr m.1))
  unfold NW at a
  intro x y
  unfold background
  split
  · rename_i b
    have order : before left (pos q (x,y)) q := by
      cases left <;> simp only [before,o,pos,ite_true,Bool.false_eq_true,ite_false] at b ⊢ <;> omega
    have no : pos q (x,y) ∉ minus n g := fun h => m.2 _ h order
    rw [actual]
    split
    · unfold sample
      split
      · exact (Fold.Strip.template_law 0).bin _ _
      exact Nat.zero_le _

    exact Nat.le_refl _
  exact Nat.zero_le _

end GuardStrips.SquareHall.RigidCut.Cost.Twin
