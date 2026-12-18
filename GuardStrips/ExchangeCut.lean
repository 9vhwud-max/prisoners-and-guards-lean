import GuardStrips.Exchange
import GuardStrips.ExchangeCount

/-! The maximum difference between selected holes and a cover of their
conflicts is the cylinder deficit. Taking every hole gives equality;
smaller selections give purely local lower certificates. -/
namespace GuardStrips.Arms.Exchange
open Rings Band Rigid

private theorem plus (k : Nat) (a b : Nat → Nat) :
    sum k (fun i => a i + b i) = sum k a + sum k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sum,List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton] at *
    omega

private theorem addTotal (d w : Nat) (a b : Rigid.Grid) :
    Rigid.total d w (fun i j => a i j + b i j) = Rigid.total d w a + Rigid.total d w b := by
  simp only [Rigid.total,plus]

theorem splice_count (n : Nat) (hn : 20 ≤ n) (f : Field) (p : Plan) (U V : Mask) (v h : Bool) :
    Rigid.total (5*blocks n+3) (2*n) (splice n f p U V v h) +
      sum (5*blocks n) (line n (loss n f p V) v h) =
    Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) +
      sum (5*blocks n) (line n (gain n f p U) v h) := by
  have cell (t j : Nat) :
      splice n f p U V v h t j + change n (loss n f p V) v h t j =
      hybrid n f p v h t j + change n (gain n f p U) v h t j := by
    unfold splice hybrid change loss
    split <;> first | omega | split <;> omega
  have count (a : Values) := show
      Rigid.total (5*blocks n+3) (2*n) (change n a v h) =
        sum (5*blocks n) (line n a v h) from exchange_count n hn a v h
  rw [← count,← count,← addTotal,← addTotal]
  exact congrArg (Rigid.total _ _) (funext fun i => funext (cell i))

variable {n : Nat} {f : Field} {p : Plan} {U V : Mask}

/-- No double charging, even if several restored sites share a conflict. -/
theorem credit_cut (hn : 20 ≤ n) (ok : legal n f) (safe : Covers n f p U V) :
    amount n (gain n f p U) ≤ amount n (loss n f p V) + credits n f p := by
  have side (v h : Bool) :
      sum (5*blocks n) (line n (gain n f p U) v h) ≤
      sum (5*blocks n) (line n (loss n f p V) v h) + credit n f p v h := by
    have t := (cylinder_bound (by omega : 2 ≤ 5*blocks n+3) (by omega : 3 ≤ 2*n)
      (splice_cylinder hn ok safe v h)).1
    rw [show 3*(5*blocks n+3)+1 = 5*(3*blocks n+2) by omega, Nat.mul_assoc] at t
    have := splice_count n hn f p U V v h
    unfold credit
    omega
  have := side false false
  have := side false true
  have := side true false
  have := side true true
  rw [amount_sides,amount_sides]
  unfold credits
  omega

def allSites : Mask := fun _ _ _ _ => true

theorem full_cut (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    Covers n f p allSites allSites ∧
    amount n (gain n f p allSites) = amount n (loss n f p allSites) + credits n f p := by
  refine ⟨by unfold Covers; intros; rfl,?_⟩
  have side (v h : Bool) :
      sum (5*blocks n) (line n (gain n f p allSites) v h) =
      sum (5*blocks n) (line n (loss n f p allSites) v h) + credit n f p v h := by
    have eq : splice n f p allSites allSites v h = target p v h := by
      funext t j
      have mod_eq : target p v h t (j%(2*n)) = target p v h t j := by
        have b (k : Nat) : (j%(2*n)+k)%2 = (j+k)%2 := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd j (Nat.dvd_mul_right 2 n), ← Nat.add_mod]
        simp only [target,Diagonal.stripe,Nat.add_left_comm 1,b]
      simp only [splice,hybrid,change,gain,loss,allSites,ite_true]
      split
      · omega
      · rename_i z
        rw [graft,ite_eq_right z]; omega
    have t := splice_count n hn f p allSites allSites v h
    rw [eq,target_sum] at t
    have := hybrid_bound n hn f ok p v h
    unfold credit
    omega
  have := side false false
  have := side false true
  have := side true false
  have := side true true
  rw [amount_sides,amount_sides]
  unfold credits
  omega

theorem max_cut (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) (b : Nat) :
    b ≤ credits n f p ↔ ∃ U V, Covers n f p U V ∧
      b + amount n (loss n f p V) ≤ amount n (gain n f p U) := by
  constructor
  · intro e
    obtain ⟨s,g⟩ := full_cut n hn f ok p
    exact ⟨_,_,s,by omega⟩
  · rintro ⟨U,V,s,g⟩
    have := credit_cut hn ok s
    omega

/-- The exact unpaid amount using the proposed cover instead of an
unobservable bulk shortfall. A deficient cut need not be maximal. -/
def cutDebt (n : Nat) (f : Field) (p : Plan) (U V : Mask) :=
  over n f + 2*amount n (extra n f p) + 2*amount n (loss n f p V) -
    (under n f + 2*amount n (gain n f p U))

theorem debt_cut (hn : 20 ≤ n) (ok : legal n f) (safe : Covers n f p U V) :
    debt n f p ≤ cutDebt n f p U V := by
  have := credit_cut hn ok safe
  unfold cutDebt debt
  omega

theorem cut_criterion (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (near : Small (fun n => Digits.square n - Rings.total n (F n))) :
    Fifth Digits.square ↔ ∃ U V : Nat → Mask,
      (∀ n, 20 ≤ n → Covers n (F n) (p n) (U n) (V n)) ∧
      Small (fun n => cutDebt n (F n) (p n) (U n) (V n)) := by
  rw [optimal_iff F p ok near]
  constructor
  · intro d
    refine ⟨fun _ => allSites,fun _ => allSites,fun n hn =>
      (full_cut n hn _ (ok n hn) (p n)).1, small_dom d 0 1 ?_⟩
    intro n hn
    have := (full_cut n hn _ (ok n hn) (p n)).2
    simp only [cutDebt,debt,this]
    omega
  · rintro ⟨U,V,s,d⟩
    refine small_dom d 0 1 ?_
    intro n hn
    simpa using debt_cut hn (ok n hn) (s n hn)

end GuardStrips.Arms.Exchange
