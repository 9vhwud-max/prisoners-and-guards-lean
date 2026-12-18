import GuardStrips.FoldModel

/-! # Insertion vacancies and repeated deletions in a fold

Insertions project to reference blanks, deletions to reference ones.
Thus a deletion is permanent, even before legality of the final field
has been established. An earlier copy of a hole on the same orbit
supplies the full deletion credit after the initial collar.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1200000
variable {n N i k : Nat} {s : Point → Prop} {f : Field} {p : Point}

private theorem zero {w : Point} {j : Nat}
    (never : ∀ h, h<j → ∀ a ∈ plus n f, live n k h s a → slot n N h a ≠ w)
    (clear : reference N w.1 w.2 = 0 ∨
      ∃ h, h<j ∧ ∃ a ∈ minus n f, slot n N h a = w) :
    stack n N k f s j w.1 w.2 = 0 := by
  induction j with
  | zero =>
    rw [stack]
    exact clear.resolve_right (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ j ih =>
    rw [stack]
    simp only [overlay,Prod.eta]
    split
    · rename_i h
      obtain ⟨a,ma,e⟩ := List.mem_map.mp h
      exact False.elim (never j (by omega) a (mem_select.mp ma).1 (mem_select.mp ma).2 e)
    split
    · rfl
    rename_i no
    apply ih (fun h l => never h (by omega))
    rcases clear with u|⟨h,l,a,ma,e⟩
    · exact .inl u
    have d : h ≠ j := by
      intro eq
      subst h
      exact no (List.mem_map.mpr ⟨a,ma,e⟩)
    exact .inr ⟨h,by omega,a,ma,e⟩

private theorem projects (big : n+20*k+1≤N) (odd : N%2=1)
    (li : i<4*k) (m : NW n p) :
    reference N (slot n N i p).1 (slot n N i p).2 = reference n p.1 p.2 :=
  (agreed (t:=i/4) (e:=east i) (s:=south i) (q:=p)
    (by omega) odd m (by unfold close;omega)).2

theorem vacant (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (li : i<4*k) (mp : p ∈ plus n f) (hp : live n k i s p) :
    stack n N k f s i (slot n N i p).1 (slot n N i p).2 = 0 := by
  have pm := supp p (List.mem_append.mpr (.inl mp))
  refine zero ?_ (.inl ((projects big odd li pm).trans (extras_mem.mp mp).2.2.2))
  intro j l a ma ha eq
  have am := supp a (List.mem_append.mpr (.inl ma))
  obtain ⟨u,v,x,y⟩ := coincide big (by omega) li am pm eq
  simp only [east,south,decide_eq_decide] at u v
  exact uniq a ma ha.2.2 p mp hp.2.2 ⟨i/4-j/4,by omega,by omega,by omega⟩

private theorem erased (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) {j : Nat}
    (li : i<4*k) (mp : p ∈ minus n f) (le : j≤4*k)
    (prior : ∃ h, h<j ∧ ∃ a ∈ minus n f, slot n N h a = slot n N i p) :
    stack n N k f s j (slot n N i p).1 (slot n N i p).2 = 0 := by
  refine zero ?_ (.inr prior)
  intro h lh a ma _ eq
  have pm := supp p (List.mem_append.mpr (.inr mp))
  have am := supp a (List.mem_append.mpr (.inl ma))
  have old : reference N (slot n N h a).1 (slot n N h a).2 = 0 :=
    (projects big odd (by omega) am).trans (extras_mem.mp ma).2.2.2
  rw [eq,projects big odd li pm] at old
  exact Nat.zero_ne_one (old.symm.trans (holes_mem.mp mp).2.2.1)

theorem saved (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (li : i<4*k) (mp : p ∈ minus n f) (hp : n ≤ i/4) (c : credit n f p) :
    stack n N k f s i (slot n N i p).1 (slot n N i p).2 = 0 := by
  obtain ⟨a,ma,t,pos,x,y⟩ := c
  have am : a ∈ cells n := change_mem (List.mem_append.mpr (.inr ma))
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inr mp))
  have hx := (cells_mem.mp am).1
  refine erased big odd supp li mp (by omega) ⟨i-4*t,by omega,a,ma,?_⟩
  apply slot_eq am pm
  · simp only [east,decide_eq_decide]; omega
  · simp only [south,decide_eq_decide]; omega
  · omega
  omega

theorem empty (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (li : i<4*k) (mp : p ∈ minus n f) :
    stack n N k f s (4*k) (slot n N i p).1 (slot n N i p).2 = 0 :=
  erased big odd supp li mp (Nat.le_refl _) ⟨i,li,p,mp,rfl⟩

end GuardStrips.SquareHall.Fold
