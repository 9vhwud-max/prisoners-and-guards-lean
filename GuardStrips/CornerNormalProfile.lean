import GuardStrips.RegularHall

/-! The same infinite corner describes all four regular quadrants of
the repaired reference. Only the two off-diagonal quadrants of an even
board have a phase offset. Reflections put both coordinates in depth
order; no symmetry of the nine-bit masks is assumed. -/
namespace GuardStrips.SquareHall
open Rings
set_option maxHeartbeats 2000000

/-- Shift both depths by five on the two even-board cross corners. -/
def origin (n : Nat) (e s : Bool) := if e ≠ s ∧ n%2=0 then 5 else 0

private theorem outer_arm (n i t : Nat) (v a : Bool) (hi : 2*i+50 ≤ n) (ht : t<10) :
    Diagonal.arm false v (n%2) (if a then n-1-i else i) t (if a then i else n-1-i) =
      Diagonal.corner false (origin n v a) (if v then t else i) (if v then i else t) := by
  have far : ¬n-1-i < 14 := by omega
  by_cases c : i<14
  · cases v <;> cases a <;> simp [Diagonal.arm,c,far,origin]
  have stop : ¬i ≤ t+4 := by omega
  have lo : t≤i := by omega
  cases v <;> cases a <;> by_cases e : n%2=0 <;>
    simp [Diagonal.arm,Diagonal.corner,origin,Diagonal.stripe,c,far,e,stop,
      Nat.min_eq_left lo,Nat.max_eq_right lo,Nat.min_eq_right lo,Nat.max_eq_left lo] <;>
    split <;> first | rfl | split <;> first | rfl | omega

private theorem outer_ring (n x y : Nat) (e s : Bool) (hi : 2*x+50≤n ∧ 2*y+50≤n)
    (small : ¬(10≤x ∧ 10≤y)) :
    let p := cornerAt n e s x y
    Diagonal.ring false (n%2) p.1 p.2 (n-1-p.1) (n-1-p.2) =
      Diagonal.corner false (origin n e s) x y := by
  have a : n-1-(n-1-x)=x := by omega
  have b : n-1-(n-1-y)=y := by omega
  have u : 10≤n-1-x := by omega
  have r : 10≤n-1-y := by omega
  cases e <;> cases s <;>
    simp only [cornerAt,Bool.false_eq_true,ite_false,ite_true,a,b,Diagonal.ring]
  · by_cases h : y<10
    · rw [ite_eq_left (by omega)]
      exact outer_arm n x y false false hi.1 h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact outer_arm n y x true true hi.2 (by omega)
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    by_cases h : x<10
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      simpa [origin] using outer_arm n y x true false hi.2 h
    rw [ite_eq_left (by omega)]
    simpa [origin] using outer_arm n x y false true hi.1 (by omega)
  · by_cases h : x<10
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      simpa [origin] using outer_arm n y x true false hi.2 h
    rw [ite_eq_left (by omega)]
    simpa [origin] using outer_arm n x y false true hi.1 (by omega)
  · rw [ite_eq_right (by omega)]
    by_cases h : y<10
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact outer_arm n x y false false hi.1 h
    rw [ite_eq_left (by omega)]
    exact outer_arm n y x true true hi.2 (by omega)

theorem corner_phase (x y a b : Nat) (ha : a%5=0) (phase : a%10=b%10) :
    Diagonal.corner false a x y = Diagonal.corner false 0 (x+b) (y+b) := by
  simp only [Diagonal.corner,Bool.false_eq_true,false_and,ite_false,Nat.add_zero]
  have mn : min (x+b) (y+b) = min x y + b := by omega
  have mx : max (x+b) (y+b) = max x y + b := by omega
  rw [mn,mx]
  split
  · rw [ite_eq_left (by omega),show (min x y+a)%10=(min x y+b)%10 by omega,
      show 4+(x+b)-(y+b)=4+x-y by omega]
  rw [ite_eq_right (by omega)]
  unfold Diagonal.stripe
  rw [show (min x y+b)%5=min x y%5 by omega,show (1+(max x y+b))%2=(1+(max x y+a))%2 by omega]

private theorem pruned {n x y : Nat} (e s : Bool) (hi : 2*x+50≤n ∧ 2*y+50≤n) :
    let p := cornerAt n e s x y
    Diagonal.paint false n p.1 p.2 = Diagonal.corner false (origin n e s) x y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    dsimp only
    rw [Diagonal.paint,ite_eq_right (by omega)]
    by_cases lo : 10≤x ∧ 10≤y
    · rw [ite_eq_left (by cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega)]
      have next := ih (n-20) (by omega) (x:=x-10) (y:=y-10) (by omega)
      dsimp only at next
      have u : (cornerAt n e s x y).1 - 10 = (cornerAt (n-20) e s (x-10) (y-10)).1 := by
        cases e <;> simp [cornerAt] <;> omega
      have v : (cornerAt n e s x y).2 - 10 = (cornerAt (n-20) e s (x-10) (y-10)).2 := by
        cases s <;> simp [cornerAt] <;> omega
      rw [u,v,next]
      let a := origin n e s
      have parity : origin (n-20) e s = a := by
        unfold a origin; rw [show (n-20)%2=n%2 by omega]
      have ha : a%5=0 := by unfold a origin; split <;> decide
      rw [parity,corner_phase (x-10) (y-10) a (a+10) ha (by omega),
        corner_phase x y (origin n e s) a ha rfl,
        show x-10+(a+10)=x+a by omega,show y-10+(a+10)=y+a by omega]
    · rw [ite_eq_right (by cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega)]
      exact outer_ring n x y e s hi lo

/-- A single, uncut mask schedule governs every corner away from the
outer corrections and the finite embedded core. -/
theorem corner_profile {n x y : Nat} (e s : Bool) (lo : 10≤x ∧ 10≤y)
    (hi : 2*x+50≤n ∧ 2*y+50≤n) :
    let p := cornerAt n e s x y
    reference n p.1 p.2 = Diagonal.corner false (origin n e s) x y := by
  have aux (i j : Nat) (h : Diagonal.inside n i j) :
      reference n i j = Diagonal.paint false n i j := by
    have h' := h
    unfold Diagonal.inside at h'
    rw [reference,BandRepair.repaired,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),Corner.improved,
      ite_eq_right (by omega),ite_eq_right (by omega),Diagonal.paint,
      ite_eq_right (by omega),ite_eq_left h]
    conv => rhs; rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_left h]
  refine Eq.trans (aux _ _ ?_) (pruned e s hi)
  cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega

end GuardStrips.SquareHall
