import GuardStrips.LayerExampleActive

/-! # Active alternating walks and translated clashes

Use a single representative of each connected component as a colour.
If no allocation exists, a translated clash lies in one component. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings Hall RigidCut
set_option maxHeartbeats 1600000

inductive Walk (n : Nat) (f : Field) (p : Point) : Point → Nat → Prop
 | here : Walk n f p p 0
 | add {a q : Point} {k : Nat} (prev : Walk n f p a k) (ma : a ∈ minus n f)
     (mq : q ∈ plus n f) (edge : Active n f q a) : Walk n f p q (k+1)
 | del {a q : Point} {k : Nat} (prev : Walk n f p a k) (ma : a ∈ plus n f)
     (mq : q ∈ minus n f) (edge : Active n f a q) : Walk n f p q (k+1)

def Linked (n : Nat) (f : Field) (p q : Point) := ∃ k, Walk n f p q k

variable {n k l : Nat} {f : Field} {p q r : Point}

theorem Walk.concat (a : Walk n f p q k) (b : Walk n f q r l) :
    Walk n f p r (k+l) := by
  induction b with
  | here => exact a
  | add _ u v e ih => exact .add ih u v e
  | del _ u v e ih => exact .del ih u v e

theorem Walk.flip (a : Walk n f p q k) : Walk n f q p k := by
  induction a with
  | here => exact .here
  | add _ u v e ih => simpa only [Nat.add_comm 1] using Walk.concat (.del .here v u e) ih
  | del _ u v e ih => simpa only [Nat.add_comm 1] using Walk.concat (.add .here v u e) ih

theorem Linked.symm (h : Linked n f p q) : Linked n f q p :=
  let ⟨k,w⟩ := h; ⟨k,w.flip⟩

theorem Linked.trans (a : Linked n f p q) (b : Linked n f q r) : Linked n f p r :=
  let ⟨_,x⟩ := a; let ⟨_,y⟩ := b; ⟨_,x.concat y⟩

private def cls (n : Nat) (f : Field) (p q : Point) := q∈cells n ∧ Linked n f p q

open Classical in
private noncomputable def pick (X : Point → Prop) : Point :=
  if h : ∃ q, X q then Classical.choose h else (0,0)

private def code (n : Nat) (p : Point) := p.1*n + p.2

noncomputable def component (n : Nat) (f : Field) (p : Point) :=
  code n (pick (cls n f p))

private theorem picked (f : Field) (a : p ∈ cells n) :
    cls n f p (pick (cls n f p)) := by
  have ex : ∃q, cls n f p q := ⟨p,a,0,.here⟩
  rw [pick,dite_eq_left ex]
  exact Classical.choose_spec ex

private theorem code_lt (a : p ∈ cells n) {x : Nat} (h : p.1<x) :
    code n p < x*n := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right n h)
  unfold code
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (cells_mem.mp a).2 _

theorem component_same (a : Linked n f p q) : component n f p = component n f q := by
  have h : cls n f p = cls n f q := by
    funext r
    exact propext ⟨fun ⟨m,w⟩ => ⟨m,a.symm.trans w⟩,fun ⟨m,w⟩ => ⟨m,a.trans w⟩⟩
  rw [component,component,h]

theorem same_component (a : p ∈ cells n) (b : q ∈ cells n)
    (eq : component n f p = component n f q) : Linked n f p q := by
  have uniq (u v : Point) (m : u∈cells n) (l : v∈cells n) (e : code n u = code n v) :
      u=v := by
    rcases Nat.lt_trichotomy u.1 v.1 with h|h|h
    · have := code_lt m h; unfold code at *; omega
    · unfold code at e;rw [h] at e;exact Prod.ext h (by omega)
    have := code_lt l h; unfold code at *; omega
  obtain ⟨m,d⟩ := picked f a
  obtain ⟨l,g⟩ := picked f b
  rw [uniq _ _ m l eq] at d
  exact d.trans g.symm

theorem component_colouring (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (diff : Apart (plus n f) (component n f)) :
    Split (plus n f) (minus n f) (pieces (plus n f) (minus n f) (component n f) (n*n)) := by
  apply active_colouring hn ok supp _ _ diff
  · intro p m
    have a := (picked f (change_mem m)).1
    exact code_lt a (cells_mem.mp a).1
  intro p mp q mq edge
  exact component_same ⟨1,.del .here mp mq edge⟩

theorem Walk.span (a : Walk n f p q k) :
    q.1 ≤ p.1+2*k ∧ q.2 ≤ p.2+2*k := by
  induction a with
  | here => omega
  | add _ _ _ e ih | del _ _ _ e ih =>
    have h := active_close e
    unfold close at h
    omega

theorem Walk.parity (a : Walk n f p q k) (mp : p ∈ plus n f) :
    (q ∈ plus n f → k%2=0) ∧ (q ∈ minus n f → k%2=1) := by
  have bad (u : Point) (a : u ∈ plus n f) (b : u ∈ minus n f) : False := by
    have := extras_mem.mp a
    have := holes_mem.mp b
    omega
  induction a with
  | here => exact ⟨fun _ => rfl, fun m => False.elim (bad _ mp m)⟩
  | add _ u v _ ih =>
    have := ih.2 u
    exact ⟨fun _ => by omega,fun m => False.elim (bad _ v m)⟩
  | del _ u v _ ih =>
    have := ih.1 u
    exact ⟨fun m => False.elim (bad _ m v),fun _ => by omega⟩

theorem obstruction (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (no : ¬ ∃ bs, Split (plus n f) (minus n f) bs) :
    ∃ p ∈ plus n f, ∃ q ∈ plus n f, ∃ t k : Nat, 0<t ∧
      close q (p.1+10*t,p.2+10*t) ∧ Walk n f p q k ∧
      p.1+8 ≤ q.1 ∧ p.2+8 ≤ q.2 ∧ 5*t ≤ k+1 ∧ k%2=0 := by
  have h : ¬ Apart (plus n f) (component n f) :=
    fun diff => no ⟨_,component_colouring hn ok supp diff⟩
  simp only [Apart,Classical.not_forall,Classical.not_not] at h
  obtain ⟨q,mq,p,mp,eq,t,ht,edge⟩ := h
  have mem (u : Point) (m : u ∈ plus n f) : u ∈ cells n :=
    change_mem (n:=n) (f:=f) (g:=reference n) (List.mem_append.mpr (.inl m))
  obtain ⟨k,w⟩ := same_component (mem p mp) (mem q mq) eq.symm
  have := w.span
  refine ⟨p,mp,q,mq,t,k,ht,edge,w,?_,?_,?_,(w.parity mp).1 mq⟩
  all_goals simp only [close] at edge;omega

end GuardStrips.SquareHall.Layer.Wall
