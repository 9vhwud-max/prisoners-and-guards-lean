import GuardStrips.RigidBridge

/-! Delete a repeat of an ordered pair of columns, and wrap the deleted
segment to form a cylinder. Both the join check and score splitting take
place in the original list semantics. -/
namespace GuardStrips.Rigid

variable {h : Nat}

def column (x : Board h) (j : Nat) := x[j]?.getD (blank h)

private theorem in_range (x : Board h) {j : Nat} (hj : j<x.length) :
    x[j]? = some (column x j) := by simp [column,List.getElem?_eq_getElem hj]

private theorem tail_ok (x : Board h) (c : Option (Col h)) (ok : checkFrom c x)
    {j : Nat} (hj : j < x.length) :
    checkFrom (some (column x j)) (x.drop (j+1)) := by
  induction x generalizing c j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => exact ok.2
    | succ j => exact ih (some a) ok.2 (j:=j) (by simpa using hj)

private theorem interior (x : Board h) (ok : checkFrom none x)
    {j : Nat} (hj : j+2<x.length) :
    good (some (column x (j+2))) (column x (j+1)) (some (column x j)) = true := by
  have ok' := tail_ok x _ ok (j:=j) (by omega)
  have h1 : j+1 < x.length := by omega
  rw [List.drop_eq_getElem_cons h1,checkFrom] at ok'
  have e := ok'.1
  rw [List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,in_range _ hj] at e
  simpa only [column,List.getElem?_eq_getElem h1,Option.getD_some] using e

def cut (x : Board h) (i L : Nat) := x.take i ++ x.drop (i+L)

theorem cut_ok (x : Board h) (i L : Nat) (c : Option (Col h)) (ok : checkFrom c x)
    (room : i+L+1 < x.length)
    (first : column x i = column x (i+L))
    (second : column x (i+1) = column x (i+L+1)) :
    checkFrom c (cut x i L) ∧ (cut x i L).head? = x.head? := by
  induction i generalizing x c with
  | zero =>
    simp only [Nat.zero_add] at room first second
    have hr : L < x.length := by omega
    have hr' : 0 < x.length := by omega
    have t := tail_ok x _ ok hr
    have hc : checkFrom c (x.drop 0) := by simpa using ok
    rw [List.drop_eq_getElem_cons hr', checkFrom] at hc
    have g := hc.1
    rw [List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,
      in_range _ (by omega : 0+1<x.length)] at g
    have fa : x[0] = column x L := by
      simpa only [column,List.getElem?_eq_getElem hr',Option.getD_some] using first
    have fb : x[L] = column x L := by simp [column,List.getElem?_eq_getElem hr]
    rw [fa, second] at g
    simp only [cut,Nat.zero_add,List.take_zero,List.nil_append]
    rw [List.drop_eq_getElem_cons hr,checkFrom,List.head?_cons,
      List.head?_eq_getElem? (l := x),in_range _ hr',first,fb]
    refine ⟨⟨?_,t⟩,rfl⟩
    rw [List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,in_range _ room]
    exact g
  | succ i ih =>
    cases x with
    | nil => simp at room
    | cons b xs =>
      rw [List.length_cons] at room
      rw [show i+1+L=i+L+1 by omega] at first second
      obtain ⟨q,r⟩ := ih xs (some b) ok.2 (by omega) first second
      have eq : cut (b::xs) (i+1) L = b :: cut xs i L := by
        simp [cut,show i+1+L=i+L+1 by omega]
      rw [eq,checkFrom,r]
      exact ⟨⟨ok.1,q⟩, rfl⟩

theorem score_append (x y : Board h) : score (x++y) = score x + score y := by
  induction x with
  | nil => simp [score]
  | cons b xs ih => simp [score,ih,Nat.add_assoc]

private theorem prefix_score (x : Board h) {L : Nat} (lim : L≤x.length) :
    score (x.take L) = sum L (fun j => pop (column x j)) := by
  induction L with
  | zero => rfl
  | succ j ih =>
    rw [List.take_add_one,in_range _ lim,sum_step,score_append,ih (by omega)]
    simp [score]

theorem cut_score (x : Board h) (i L : Nat) (room : i+L ≤ x.length) :
    score x = score (cut x i L) + sum L (fun j => pop (column x (i+j))) := by
  have p : score x = score (x.take i) + score (x.drop i) := by
    rw [← score_append,List.take_append_drop]
  have q : score (x.drop i) = score ((x.drop i).take L) + score (x.drop (i+L)) := by
    rw [← List.drop_drop,← score_append,List.take_append_drop]
  rw [p,q,cut,score_append,prefix_score (x.drop i) (L:=L) (by rw [List.length_drop]; omega)]
  simp only [column,List.getElem?_drop]
  omega

def ringCol (x : Board h) (i L j : Nat) := column x (i+j%L)

private theorem match_pair (x : Board h) (i L : Nat) (lo : 3≤L)
    (first : column x i = column x (i+L))
    (second : column x (i+1) = column x (i+L+1))
    {j : Nat} (lim : j≤L+1) :
    ringCol x i L j = column x (i+j) := by
  unfold ringCol
  rcases (show j<L ∨ j=L ∨ j=L+1 by omega) with s|rfl|rfl
  · rw [Nat.mod_eq_of_lt s]
  · simpa using first
  · rw [show (L+1)%L = 1 by
      rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<L)]]
    rw [← Nat.add_assoc]
    exact second

theorem wrap (hh : 2≤h) (x : Board h) (i L : Nat) (lo : 3≤L)
    (ok : checkFrom none x)
    (room : i+L+1 < x.length)
    (first : column x i = column x (i+L))
    (second : column x (i+1) = column x (i+L+1)) :
    Cylinder (decode (ringCol x i L)) h L ∧
    score x = score (cut x i L) + total h L (decode (ringCol x i L)) := by
  have r := @match_pair h x i L lo first second
  constructor
  · apply cylinder_from_cols hh
    · intro j; simp [ringCol]
    intro j
    have ht := Nat.mod_lt j (by omega : 0<L)
    have a (k : Nat) (hk : k ≤ 2) : ringCol x i L (j+k) = column x (i+j%L+k) := by
      have t : ringCol x i L (j+k) = ringCol x i L (j%L+k) := by simp [ringCol]
      rw [t,r (by omega),Nat.add_assoc]
    rw [a 2 (by omega),a 1 (by omega),show ringCol x i L j = column x (i+j%L) from a 0 (by omega)]
    exact interior x ok (by omega)
  · rw [board_count L (ringCol x i L) _ (fun _ _ _ => rfl),cut_score x i L (by omega)]
    congr 1
    apply sum_congr
    intro j hj
    rw [r (by omega)]

end GuardStrips.Rigid