import GuardStrips.CornerNormalProfile

/-! Pack all four source quadrants into four disjoint diagonal intervals
of a single NW region. The target order is a multiple of twenty. -/
namespace GuardStrips.SquareHall
open Rings
set_option maxHeartbeats 1500000

/-- The single closed region used for *both* signs of a test edit. -/
def NW (n : Nat) (p : Point) : Prop :=
  (12 ≤ p.1 ∧ 2*p.1+54 ≤ n) ∧ (12 ≤ p.2 ∧ 2*p.2+54 ≤ n)

namespace Normal

def side (n : Nat) := 80*n+200
def high (n x : Nat) := decide (n ≤ 2*x)
def start (n : Nat) (e s : Bool) :=
  (if e then 10*n else 0) + (if s then 20*n else 0) + 20 + origin n e s
def offset (n : Nat) (p : Point) := start n (high n p.1) (high n p.2)
def pack (n : Nat) (p : Point) : Point :=
  if p.1<n ∧ p.2<n then
    (level n p.1 + offset n p, level n p.2 + offset n p)
  else (side n+p.1,side n+p.2)

variable {n x : Nat} {p q : Point}

theorem pack_eq (h : p ∈ cells n) :
    pack n p = (level n p.1 + offset n p, level n p.2 + offset n p) :=
  ite_eq_left (cells_mem.mp h)

theorem depth (h : p ∈ cells n) :
    cornerAt n (high n p.1) (high n p.2) (level n p.1) (level n p.2) = p := by
  obtain ⟨a,b⟩ := cells_mem.mp h
  apply Prod.ext <;> simp only [cornerAt,high,level,decide_eq_true_eq] <;> split <;> omega

theorem pack_NW (h : p ∈ cells n) : NW (side n) (pack n p) := by
  rw [pack_eq h]
  have bd : 20 ≤ offset n p ∧ offset n p ≤ 30*n+25 := by
    unfold offset start origin
    repeat' first | omega | split
  unfold NW side level
  simp only
  omega

theorem pack_mem (h : p ∈ cells n) : pack n p ∈ cells (side n) := by
  have := pack_NW h
  unfold NW at this
  rw [cells_mem]
  omega

private theorem tag (hn : 20 ≤ n) (i j : Nat) (e s d t : Bool)
    (eq : level n i + start n e s = level n j + start n d t) : e = d ∧ s = t := by
  have a : level n i ≤ n := by unfold level; omega
  have b : level n j ≤ n := by unfold level; omega
  have c : origin n e s ≤ 5 := by unfold origin; split <;> omega
  have f : origin n d t ≤ 5 := by unfold origin; split <;> omega
  unfold start at eq
  cases e <;> cases s <;> cases d <;> cases t <;>
    simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> first | simp | omega
  all_goals omega

theorem pack_inj (hn : 20 ≤ n) (p q : Point) (eq : pack n p = pack n q) : p=q := by
  by_cases hp : p ∈ cells n
  · have a := (cells_mem.mp (pack_mem hp)).1
    rw [eq] at a
    by_cases hq : q ∈ cells n
    · rw [pack_eq hp,pack_eq hq] at eq
      obtain ⟨l,r⟩ := Prod.mk.inj eq
      obtain ⟨e,s⟩ := tag hn _ _ _ _ _ _ l
      unfold offset at l r
      rw [e,s] at l r
      have v := depth hp
      rw [e,s,Nat.add_right_cancel l,Nat.add_right_cancel r,depth hq] at v
      exact v.symm
    · rw [cells_mem] at hq
      simp only [pack,hq,ite_false] at a
      omega
  · rw [cells_mem] at hp
    by_cases hq : q ∈ cells n
    · have a := (cells_mem.mp (pack_mem hq)).1
      rw [← eq] at a
      simp only [pack,hp,ite_false] at a
      omega
    · rw [cells_mem] at hq
      simp only [pack,hp,hq,ite_false,Prod.mk.injEq,Nat.add_left_cancel_iff] at eq
      exact Prod.ext eq.1 eq.2

theorem pack_agrees (h : p ∈ cells n) (good : safe n p) :
    reference (side n) (pack n p).1 (pack n p).2 = reference n p.1 p.2 := by
  have a := corner_profile (high n p.1) (high n p.2)
    ⟨good.1.1,good.2.1⟩ ⟨good.1.2,good.2.2⟩
  dsimp only at a
  rw [depth h] at a
  have nw := pack_NW h
  unfold NW at nw
  have b := corner_profile (n:=side n) (x:=(pack n p).1) (y:=(pack n p).2)
    false false (by omega) (by omega)
  have zero : origin (side n) false false = 0 := by simp [origin]
  rw [a]
  refine Eq.trans b ?_
  rw [zero,pack_eq h]
  apply Eq.symm
  apply corner_phase
  · unfold origin; split <;> decide
  · unfold offset start
    split <;> split <;> omega

end Normal
end GuardStrips.SquareHall
