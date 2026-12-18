import GuardStrips.TracePlant

/-! # Repeat a spaced finite gain along all four corners

Number the placements in blocks of four. The quotient is the translation
index and the two low bits select the reflections. Separation is only
required for additions. Repeated deletions cannot hurt legality and
may increase the gain, so the population estimate is one-sided.
-/
namespace GuardStrips.SquareHall.TracePlant
open Rings Normal
variable {n N k d : Nat} {f : Field}

private def east (i : Nat) := decide (2 ≤ i%4)
private def south (i : Nat) := decide (i%2=1)

private theorem apart {i j : Nat} (lt : i < j) :
    i/4 ≠ j/4 ∨ east i ≠ east j ∨ south i ≠ south j := by
  simp only [east,south,ne_eq,decide_eq_decide]
  omega

private noncomputable def stack (n N d : Nat) (f : Field) : Nat → Field
  | 0 => reference N
  | i+1 => plant n f (reference n) (stack n N d f i)
      (J n N (d*(i/4)) (east i) (south i))

private theorem clear_at (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (sep : Spaced n f d) {i j : Nat} (ord : i ≤ j)
    (room : n+20*(d*(j/4))+1 ≤ N) {p q : Point}
    (mp : p ∈ plus n f) (mq : q ∈ cells n) (near : close p q) :
    let w := J n N (d*(j/4)) (east j) (south j) q
    stack n N d f i w.1 w.2 ≤ reference N w.1 w.2 := by
  dsimp only
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [stack]
    simp only [plant,Prod.eta]
    split
    · rename_i h
      obtain ⟨a,ma,eq⟩ := List.mem_map.mp h
      exact False.elim (disjoint room (by omega) (apart ord) supp sep ma mp mq near eq)
    split
    · exact Nat.zero_le _
    exact ih (by omega)

private theorem count_stack (hn : 20≤n) (big : n+20*(d*k)+1≤N) (odd : N%2=1)
    (ok : legal n f) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (sep : Spaced n f d) {i : Nat} (le : i ≤ 4*k) :
    legal N (stack n N d f i) ∧
    total N (reference N) + i*total n f ≤
      total N (stack n N d f i) + i*total n (reference n) := by
  induction i with
  | zero =>
    rw [stack,Nat.zero_mul,Nat.zero_mul]
    exact ⟨BandRepair.repaired_legal N (by omega),Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨bk,prev⟩ := ih (by omega)
    have size := Nat.mul_le_mul_left d (show i/4 ≤ k by omega)
    have room : n+20*(d*(i/4))+1 ≤ N := by omega
    obtain ⟨v,step⟩ := grow (e:=east i) (s:=south i) hn room odd ok supp bk
      (fun _ mp _ mq near => clear_at supp sep (Nat.le_refl i) room mp mq near)
    rw [stack,Nat.succ_mul,Nat.succ_mul]
    exact ⟨v,by omega⟩

theorem repeat_four {n N k d : Nat} {f : Field} (hn : 20≤n) (big : n+20*(d*k)+1≤N)
    (odd : N%2=1) (ok : legal n f) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (sep : Spaced n f d) : ∃ b, legal N b ∧ total N (reference N) + 4*k*total n f ≤
      total N b + 4*k*total n (reference n) :=
  ⟨_,count_stack hn big odd ok supp sep (Nat.le_refl (4*k))⟩

end GuardStrips.SquareHall.TracePlant
