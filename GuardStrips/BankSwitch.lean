import GuardStrips.BankSplice

/-! Every neighbour of a tight cylinder cut forces two surpluses
in this same cut, a row away and one column to each side. -/
namespace GuardStrips.Arms.Exchange.Bank
open Rings Band Hall Rigid Rigid.Bank
variable {n : Nat} {f : Field} {p : Plan} {v h : Bool} {t x : Nat} {Q : Site → Prop}

set_option maxHeartbeats 1000000

private theorem alt (i : Nat) (p : Plan) (v h : Bool) (r : Nat) (a : r=3 ∨ r=4)
    (x : Nat) :
    target p v h (5*i+r) x = (x+(1+p v h i))%2 := by
  have : (5*i+r)/5=i := by omega
  simp only [target,Diagonal.stripe,this]
  split <;> first | omega | split <;> omega

theorem pair (hn : 20≤n) (ok : legal n f) (e : TightCut n f p Q) (i x : Nat)
    (u : i < blocks n) (v h : Bool) :
    edit n f p Q v h (5*i+3) x = target p v h (5*i+3) x ∧
    edit n f p Q v h (5*i+4) x = target p v h (5*i+4) x := by
  rw [alt i p v h 3 (.inl rfl),alt i p v h 4 (.inr rfl)]
  apply (optimal hn ok e v h).pair i _ (by omega)
  · rw [anchor,alt i p v h 3 (.inl rfl),Nat.zero_add]
  · rw [anchor,alt i p v h 4 (.inr rfl),Nat.zero_add]

/-- The alternating rows of each block are unchanged. A switch
away from the boundary can occur only directly under an occupied
alternating-row site. -/
theorem forced (hn : 20≤n) (ok : legal n f) (e : TightCut n f p Q)
    (a : (v,h,t,x) ∈ holes n f p) (b : nb n f p Q (v,h,t,x)) :
    ∃ k, (t = 5*k ∨ t = 5*k+2) ∧
      Q (v,h,5*k+1,x-1) ∧ Q (v,h,5*k+1,x+1) ∧
      (0<k → (x+p v h (k-1))%2 = 0) := by
  obtain ⟨z,_⟩ := holes_mem.mp a
  unfold zone at z
  obtain ⟨zero,one⟩ := erase hn a b
  let k := t/5
  have low : k<blocks n := by unfold k;omega
  have u := pair hn ok e k x low v h
  have row : t=5*k ∨ t=5*k+2 := by
    have aux : t=5*k ∨ t=5*k+1 ∨ t=5*k+2 ∨ t=5*k+3 ∨ t=5*k+4 := by unfold k;omega
    rcases aux with r|r|r|r|r
    · exact .inl r
    · unfold target Diagonal.stripe at one
      split at one <;> first | omega | split at one <;> omega
    · exact .inr r
    · rw [r] at zero one; omega
    · rw [r] at zero one; omega
  have pre := (optimal hn ok e v h).switch k (x-2) (by omega)
  rw [show x-2+2=x by omega,show x-2+1=x-1 by omega,show x-2+3=x+1 by omega] at pre
  obtain ⟨zz,_,left,right⟩ := pre (by rcases row with l|r;exact .inl (l ▸ zero);exact .inr (r ▸ zero))
  have e0 (j : Nat) : target p v h (5*k+1) j = 0 := by
    unfold target Diagonal.stripe
    split <;> first | omega | split <;> omega
  refine ⟨k,row,(increase (Q:=Q) (n:=n) (f:=f) hn (t:=5*k+1) (x:=x-1) (v:=v) (h:=h)
    (p:=p) (by omega) (by omega) (by rw [e0,left];omega)).2,
    (increase (Q:=Q) (n:=n) (f:=f) hn (t:=5*k+1) (x:=x+1) (v:=v) (h:=h)
      (p:=p) (by omega) (by omega) (by rw [e0,right];omega)).2,?_⟩
  intro pos
  have ph := (optimal hn ok e v h).orientation (k-1) (x-2) (1+p v h (k-1))
    (by omega) (by rw [anchor,alt _ _ _ _ 3 (.inl rfl),Nat.zero_add])
      (by rw [anchor,alt _ _ _ _ 4 (.inr rfl),Nat.zero_add])
        (by rw [show 5*(k-1)+5=5*k by omega,show x-2+2=x by omega,zz])
  omega

end GuardStrips.Arms.Exchange.Bank
