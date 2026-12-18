import GuardStrips.ReliefCharge

/-! # Refining the exceptional offsets by phase

Endpoints three or four signed offsets apart cannot themselves be
the centre of the active window. Its reference bit is therefore 1.
The ten-phase tests below use this bit as well as the two endpoints.
Coordinates are in the order of the packed NW template.
-/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut Normal
variable {n : Nat} {f : Field} {p q w : Point}
set_option maxHeartbeats 1400000

private theorem zero_test : ∀ t : Fin 10,
    template (10+t.val) (10+t.val)=1 →
    template (12+t.val) (8+t.val)=0 →
    template (11+t.val) (9+t.val)=1 → t.val=4 := by decide +kernel

private theorem five_test : ∀ t : Fin 10,
    template (15+t.val) (10+t.val)=1 →
    template (17+t.val) (8+t.val)=0 → t.val=0 ∨ t.val=3 := by decide +kernel

private theorem six_test : ∀ t : Fin 10,
    template (16+t.val) (10+t.val)=1 →
    ((template (14+t.val) (12+t.val)=0 ∧ template (15+t.val) (11+t.val)=1) ∨
     template (14+t.val) (11+t.val)=0 ∨ template (15+t.val) (12+t.val)=0) →
    t.val=0 ∨ t.val=2 ∨ t.val=4 ∨ t.val=7 := by decide +kernel

private theorem seven_test : ∀ t : Fin 10,
    template (17+t.val) (10+t.val)=1 →
    template (15+t.val) (12+t.val)=0 → t.val=2 ∨ t.val=9 := by decide +kernel

theorem packed_sees {a b : Point} (ma : a ∈ cells n) (mb : b ∈ cells n)
    (h : sees a b) (e : offset n a = offset n b) : sees (pack n a) (pack n b) := by
  have u {x y : Nat} (v : x ≤ y+1) (w : y ≤ x+1) :
      level n x ≤ level n y+1 ∧ level n y ≤ level n x+1 := by unfold level;omega
  have := u h.1 h.2.1
  have := u h.2.2.1 h.2.2.2
  rw [pack_eq ma,pack_eq mb,e]
  simp only [sees]; omega

theorem read_bit {p : Point} {x y k b : Nat}
    (h : template p.1 p.2=b) (u : p.1=x+10*k ∧ p.2=y+10*k) : template x y=b := by
  rw [←template_period x y k,←u.1,←u.2]
  exact h

/-- A double charge needs a bank request; a charge with non-eligible
owner needs a third colour. This predicate captures precisely the four
signed offset pairs used by the phase tests (6 allows two requests). -/
def Rare (d s : Int) :=
  (d=0 ∧ s=4) ∨ (d=5 ∧ s=9) ∨ (d=6 ∧ 2≤s ∧ s≤3) ∨ (d=7 ∧ s=3)

def Options (d : Int) (t : Nat) :=
  (d=0 → t=4) ∧ (d=5 → t=0 ∨ t=3) ∧
  (d=6 → t=0 ∨ t=2 ∨ t=4 ∨ t=7) ∧ (d=7 → t=2 ∨ t=9)

private theorem mask {p q w : Point} {d s : Int} {t : Fin 10} {k : Nat}
    (u : d=(q.1:Int)-q.2) (v : s=(p.1:Int)-p.2) (time : q.2=10+t.val+10*k)
    (a : sees w p) (b : sees w q) (h : Rare d s)
    (one : template q.1 q.2=1) (zero : template p.1 p.2=0)
    (middle : template w.1 w.2=1) : Options d t.val := by
  unfold sees at a b
  unfold Rare at h
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    exact zero_test t (read_bit (k:=k) one (by omega)) (read_bit (k:=k) zero (by omega))
      (read_bit (k:=k) middle (by omega))
  · intro m
    exact five_test t (read_bit (k:=k) one (by omega)) (read_bit (k:=k) zero (by omega))
  · intro m
    apply six_test t (read_bit (k:=k) one (by omega))
    by_cases z : s=2
    · exact .inl ⟨read_bit (k:=k) zero (by omega),read_bit (k:=k) middle (by omega)⟩
    by_cases y : p.2=q.2+1
    · exact .inr (.inl (read_bit (k:=k) zero (by omega)))
    exact .inr (.inr (read_bit (k:=k) zero (by omega)))
  · intro m
    exact seven_test t (read_bit (k:=k) one (by omega)) (read_bit (k:=k) zero (by omega))

theorem active_phase (mp : p ∈ requests n f) (mq : q ∈ minus n f)
    (h : Active n f p q) (rare : Rare (delta n q) (delta n p)) :
    Options (delta n q) (phase n q) := by
  have c := active_close h
  obtain ⟨w,full,a,b,e,_⟩ := h
  obtain ⟨plus,r⟩ := mem_select.mp mp
  have cp : p ∈ cells n := change_mem (List.mem_append.mpr (.inl plus))
  have cq : q ∈ cells n := change_mem (List.mem_append.mpr (.inr mq))
  have cw := full.1
  have j : close p w := by unfold close; unfold sees at a; omega
  have i := packed_sees cw cp a (same_offset r j)
  have l := packed_sees cw cq b ((same_offset r j).trans (same_offset r c).symm)
  have z := delta_eq cp
  have v := delta_eq cq
  have ne : w ≠ p := by
    intro eq
    subst w
    unfold sees at l
    unfold Rare at rare
    omega
  have on : template (pack n w).1 (pack n w).2=1 :=
    (packed_value cw (safe_of_near r j)).trans (e.resolve_right ne)
  have oq : template (pack n q).1 (pack n q).2=1 :=
    (packed_value cq (safe_of_near r c)).trans (holes_mem.mp mq).2.2.1
  have uq : 0 ≤ delta n q := by unfold Rare at rare; omega
  have depth := pack_NW cq
  have lo := depth.2.1
  let t : Fin 10 := ⟨phase n q,by unfold phase;omega⟩
  let k := (pack n q).2/10-1
  have time : (pack n q).2 = 10+t.val+10*k := by
    simp only [t,k,phase]
    omega
  exact mask (t:=t) v z time i l rare oq (phase_zero plus r) on

end GuardStrips.SquareHall.PathCharge
