import GuardStrips.TraceMap
import GuardStrips.TraceGain

/-! # Reflected trace transplant

Windows meeting an insertion need only be dominated by their reflected
source window. Elsewhere the planted field is bounded by the legal
background. Shared deletions can only improve the population gain. -/
namespace GuardStrips.SquareHall.TracePlant
open Rings Normal
set_option maxHeartbeats 1800000

private theorem axis {n N t x z : Nat} (e : Bool) (big : n+20*t+1≤N)
    (reg : 12≤x ∧ 2*x+54≤n)
    (l : z ≤ (if e then N-1-(x+10*t) else x+10*t)+1)
    (r : (if e then N-1-(x+10*t) else x+10*t) ≤ z+1) :
    0<z ∧ z+1<N ∧ ∃ a, 1≤a ∧ a+1<n ∧ ∀ i, i≤2 →
      let u := a+rev e i-1
      u≤x+2 ∧ x≤u+2 ∧ (if e then N-1-(u+10*t) else u+10*t) = z+i-1 := by
  refine ⟨?_,?_,(if e then N-1-z else z)-10*t,?_,?_,?_⟩
  · split at l <;> split at r <;> omega
  · split at l <;> split at r <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  intro i hi
  cases e <;> simp only [rev,Bool.false_eq_true,ite_true,ite_false] at * <;> omega

theorem grow {n N t : Nat} {f b : Field} {e s : Bool}
    (hn : 20≤n) (big : n+20*t+1≤N) (odd : N%2=1)
    (ok : legal n f) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bk : legal N b)
    (untouched : ∀ p ∈ plus n f, ∀ q ∈ cells n, close p q →
      b (J n N t e s q).1 (J n N t e s q).2 ≤
        reference N (J n N t e s q).1 (J n N t e s q).2) :
    legal N (plant n f (reference n) b (J n N t e s)) ∧
      total N b + total n f ≤
        total N (plant n f (reference n) b (J n N t e s)) + total n (reference n) := by
  have refok : legal n (reference n) := BandRepair.repaired_legal n hn
  have one := inj (e:=e) (s:=s) big
  have bound (p : Point) (hp : p ∈ plus n f)
      (q : Point) (mq : q ∈ cells n) (edge : close p q) :
      b (J n N t e s q).1 (J n N t e s q).2 ≤ reference n q.1 q.2 :=
    Nat.le_trans (untouched p hp q mq edge) (Nat.le_of_eq
      (agreed big odd (supp _ (List.mem_append.mpr (.inl hp))) edge).2)
  have image (q : Point) (mq : q ∈ cells n)
      (le : b (J n N t e s q).1 (J n N t e s q).2 ≤ reference n q.1 q.2) :
      plant n f (reference n) b (J n N t e s) (J n N t e s q).1 (J n N t e s q).2 ≤
        f q.1 q.2 := by
    by_cases hq : q ∈ changeSet n f (reference n)
    · rcases List.mem_append.mp hq with add|del
      · have zero : reference n q.1 q.2 = 0 := (extras_mem.mp add).2.2.2
        exact Nat.le_of_eq (plant_image ok refok one mq (by omega))
      have m : J n N t e s q ∈ (holes n f (reference n)).map (J n N t e s) :=
        List.mem_map.mpr ⟨q,del,rfl⟩
      have no : J n N t e s q ∉ (extras n f (reference n)).map (J n N t e s) := by
        intro bad
        obtain ⟨a,u,r⟩ := List.mem_map.mp bad
        have := one _ _ r
        subst a
        have := (extras_mem.mp u).2.2.1
        have := (holes_mem.mp del).2.2.2
        omega
      simp only [plant,Prod.eta,ite_eq_right no,ite_eq_left m,Nat.zero_le]
    have eq : f q.1 q.2 = reference n q.1 q.2 :=
      Classical.byContradiction (fun v => hq ((changeSet_mem ok refok).mpr ⟨mq,v⟩))
    rw [plant_outside (fun a u r => hq ((one a q r) ▸ u)),eq]
    exact le
  constructor
  · intro x y hx hy
    by_cases hit : ∃ p ∈ plus n f,
        x ≤ (J n N t e s p).1+1 ∧ (J n N t e s p).1 ≤ x+1 ∧
        y ≤ (J n N t e s p).2+1 ∧ (J n N t e s p).2 ≤ y+1
    · obtain ⟨p,hp,near⟩ := hit
      have ch : p ∈ changeSet n f (reference n) := List.mem_append.mpr (.inl hp)
      have reg := supp p ch
      rw [img (change_mem ch)] at near
      simp only [cornerAt] at near
      obtain ⟨x0,x1,a,l,r,A⟩ := axis e big reg.1 near.1 near.2.1
      obtain ⟨y0,y1,c,u,d,B⟩ := axis s big reg.2 near.2.2.1 near.2.2.2
      apply dominated ok hx hy (a:=a) (b:=c) (by omega) (by omega) _ e s
      · intro i j hi hj
        obtain ⟨l1,l2,l3⟩ := A i hi
        obtain ⟨u1,u2,u3⟩ := B j hj
        let q : Point := (a+rev e i-1,c+rev s j-1)
        have small (w : Bool) {k : Nat} (hk : k≤2) : rev w k ≤ 2 := by
          unfold rev
          split <;> omega
        have i2 := small e hi
        have j2 := small s hj
        have m : q ∈ cells n := cells_mem.mpr ⟨by unfold q; simp only; omega,
          by unfold q; simp only; omega⟩
        have edge : close p q := ⟨l2,l1,u2,u1⟩
        have eq := image q m (bound p hp q m edge)
        rw [img m] at eq
        simp only [q,cornerAt,l3,u3] at eq
        unfold window pad
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        exact eq
      · simp [span,show a≠0 by omega,show c≠0 by omega,show x≠0 by omega,
          show y≠0 by omega,r,d,x1,y1]
    · apply dominated bk hx hy hx hy (Nat.le_refl _) false false
      intro i j hi hj
      simp only [window,pad,rev,Bool.false_eq_true,ite_false]
      split
      · exact Nat.le_refl _
      unfold plant
      split
      · rename_i inList
        obtain ⟨p,hp,eq⟩ := List.mem_map.mp inList
        exact False.elim (hit ⟨p,hp,by rw [eq]; simp only; omega⟩)
      split <;> omega
  · apply plant_gain ok refok bk one
    · intro p hp
      exact (agreed big odd (supp _ hp) (show close p p by unfold close;omega)).1
    intro p hp
    have m : p ∈ cells n := change_mem (List.mem_append.mpr (.inl hp))
    have := bound p hp p m (by unfold close;omega)
    have z : reference n p.1 p.2 = 0 := (extras_mem.mp hp).2.2.2
    omega

end GuardStrips.SquareHall.TracePlant
