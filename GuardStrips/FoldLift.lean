import GuardStrips.FoldStrip
import GuardStrips.FoldQuotient

/-! # Lift the quotient matching to individual sites

No hole is shared even between different periods. Only the two
initial coordinate layers are omitted from the domain, so that the
chosen displacement (at most two) stays in the natural quadrant.
-/
namespace GuardStrips.SquareHall.Fold.Strip
open Rings Hall
set_option maxHeartbeats 1800000
variable {u : Field} {w : Nat} {p q : Point}

def request (u : Field) (p : Point) :=
  2 ≤ p.1 ∧ 2 ≤ p.2 ∧ u p.1 p.2 = 1 ∧ template p.1 p.2 = 0

def hole (u : Field) (p : Point) :=
  u p.1 p.2 = 0 ∧ template p.1 p.2 = 1

def move (p a b : Point) : Point := (p.1+b.1-a.1,p.2+b.2-a.2)
def shift (p : Point) (k : Nat) : Point := (p.1+10*k,p.2+10*k)

private theorem move_ok {a b : Point} (r : request u p)
    (h : phase a = phase p) (e : close a b) :
    close p (move p a b) ∧ phase b = phase (move p a b) := by
  simp only [request,close,move,phase,Prod.mk.injEq] at *
  omega

theorem quotient (h : Law w u) :
    Nonempty (Matching (plus (size w) (edit w u))
      (bank (size w) (edit w u)) Linked 0) := by
  have a := phase_matching (by unfold size;omega) (support w u) (unique w u) (admissible h)
  have e : select (plus (size w) (edit w u)) (fun _ => True) =
      plus (size w) (edit w u) := by simp [select]
  rw [e] at a
  exact a

private theorem roots (h : Law w u) :
    ∃ g : Point → Point,
      (∀ p, request u p → g p ∈ plus (size w) (edit w u) ∧ phase (g p) = phase p) ∧
      (∀ p q, request u p → request u q → phase p = phase q → g p = g q) := by
  have a (p : Point) : ∃ r, request u p →
      r ∈ plus (size w) (edit w u) ∧ phase r = phase p := by
    by_cases k : request u p
    · have d : p.1 ≤ p.2+w ∧ p.2 ≤ p.1+w := by
        apply Classical.byContradiction
        intro no
        have := h.outside p.1 p.2 (by omega)
        unfold request at k
        omega
      obtain ⟨r,m,e⟩ := representative d
      obtain ⟨l,t⟩ := cells_mem.mp (zone_mem (inner (ring_NW m)))
      refine ⟨r,fun _ => ⟨extras_mem.mpr ⟨l,t,?_,?_⟩,e⟩⟩
      · exact (ring_edit m).trans ((h.agree e).trans k.2.2.1)
      exact (ring_ref m).trans ((template_phase e).trans k.2.2.2)
    exact ⟨p,fun b => False.elim (k b)⟩
  let g := fun p => Classical.choose (a p)
  have e (p : Point) : request u p →
      g p ∈ plus (size w) (edit w u) ∧ phase (g p) = phase p :=
    Classical.choose_spec (a p)
  refine ⟨g,e,?_⟩
  intro p q mp mq v
  have rp : ring w (g p) := mem_ring (u:=u) (List.mem_append.mpr (.inl (e p mp).1))
  have rq : ring w (g q) := mem_ring (u:=u) (List.mem_append.mpr (.inl (e q mq).1))
  have eq := (e p mp).2.trans (v.trans (e q mq).2.symm)
  exact (phase_iff.mp eq).resolve_right (fun t => t.elim (distinct rp rq) (distinct rq rp))

theorem equivariant (h : Law w u) :
    ∃ F : Point → Point,
      (∀ p, request u p → hole u (F p) ∧ close p (F p)) ∧
      (∀ p q, request u p → request u q → F p = F q → p=q) ∧
      (∀ p, request u p → ∀ k, F (shift p k) = shift (F p) k) := by
  obtain ⟨m⟩ := quotient h
  obtain ⟨b,valid,inj⟩ := m.full
  obtain ⟨r,rep,same⟩ := roots h
  let E := plus (size w) (edit w u)
  have t (a : Point) : ∃ z, a ∈ E → close a z ∧ phase (b a) = phase z := by
    by_cases ha : a ∈ E
    · obtain ⟨z,g⟩ := (valid a ha).2
      exact ⟨z,fun _ => g⟩
    exact ⟨a,fun k => False.elim (ha k)⟩
  let y := fun a => Classical.choose (t a)
  have d (a : Point) : a ∈ E → close a (y a) ∧ phase (b a) = phase (y a) :=
    Classical.choose_spec (t a)
  let F := fun p => move p (r p) (y (r p))
  have pay (p : Point) (mp : request u p) :
      close p (F p) ∧ phase (b (r p)) = phase (F p) := by
    have e := d _ (rep p mp).1
    have a := move_ok mp (rep p mp).2 e.1
    exact ⟨a.1,e.2.trans a.2⟩
  refine ⟨F,?_,?_,?_⟩
  · intro p mp
    have v := (mem_select.mp (valid _ (rep p mp).1).1).1
    have a : ring w (b (r p)) := mem_ring (u:=u) (List.mem_append.mpr (.inr v))
    have hh := holes_mem.mp v
    have eq := (pay p mp).2
    exact ⟨⟨(h.agree eq).symm.trans ((ring_edit a).symm.trans hh.2.2.2),
      (template_phase eq).symm.trans ((ring_ref a).symm.trans hh.2.2.1)⟩,(pay p mp).1⟩
  · intro p q mp mq eq
    have e : phase (b (r p)) = phase (b (r q)) := by
      rw [(pay p mp).2,(pay q mq).2,eq]
    have g := inj _ (rep p mp).1 _ (rep q mq).1
      (bank_inj (valid _ (rep p mp).1).1 (valid _ (rep q mq).1).1 e)
    have c := (d _ (rep q mq).1).1
    unfold F at eq
    rw [g] at eq
    simp only [request,move,close,Prod.mk.injEq] at eq c mp mq
    exact Prod.ext (by omega) (by omega)
  intro p mp k
  have mq : request u (shift p k) := by
    simp only [shift,request,h.period,template_period]
    unfold request at mp
    omega
  have g := same (shift p k) p mq mp (by simp only [shift,phase,Prod.mk.injEq];omega)
  have c := (d _ (rep p mp).1).1
  unfold F
  rw [g]
  simp only [request,move,shift,close,Prod.mk.injEq] at c mp ⊢
  omega

end GuardStrips.SquareHall.Fold.Strip
