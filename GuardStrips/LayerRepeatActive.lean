import GuardStrips.LayerRepeat
import GuardStrips.RigidCutActive

/-! # Transfer active witnesses to every translated copy

Each affected three-by-three window agrees pointwise with its
original, including the test of whether its centre changed sign.
The disjoint slabs make the translated matchings jointly injective. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall RigidCut Wing
set_option maxHeartbeats 2000000

theorem all_requests {n : Nat} {f : Field} (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) : requests n f = plus n f := by
  classical
  unfold requests select
  apply List.filter_eq_self.mpr
  exact fun p hp => decide_eq_true ((Normal.NW_interior ok nw).add _ hp)

private abbrev host (n k : Nat) := n+20*(n*k)
private noncomputable abbrev rep (n : Nat) (f : Field) (k : Nat) := copies n (host n k) f k

variable {n i j k : Nat} {f : Field} {p q : Point}

private theorem unique (mp : p ∈ cells n) (mq : q ∈ cells n)
    (e : stamp n i p = stamp n j q) : i=j ∧ p=q := by
  have := cells_mem.mp mp
  have := cells_mem.mp mq
  simp only [stamp,Prod.mk.injEq] at e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have v := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at v
    omega
  · subst j
    exact ⟨rfl,Prod.ext (by omega) (by omega)⟩
  have v := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at v
  omega

private def zone (n : Nat) (p : Point) :=
  (10≤p.1 ∧ 2*p.1+50≤n) ∧ (10≤p.2 ∧ 2*p.2+50≤n)

private theorem fits (a : NW n p) : zone n p := by unfold NW at a;unfold zone;omega

private theorem agree (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) (lt : i<k) (a : zone n p) :
    let y := stamp n i p
    let N := host n k
    y ∈ cells N ∧ reference N y.1 y.2 = reference n p.1 p.2 ∧
      rep n f k y.1 y.2 = f p.1 p.2 := by
  let N := host n k
  let y := stamp n i p
  have l := Nat.mul_le_mul_left n (Nat.le_of_lt lt)
  unfold zone at a
  have mp : p ∈ cells n := cells_mem.mpr (by omega)
  have m : y ∈ cells N := by simp only [cells_mem,y,stamp,N,host];omega
  have eq : reference N y.1 y.2 = reference n p.1 p.2 := by
    simp only [y,stamp,N,host]
    rw [nw_reference (by omega) (by omega),nw_reference (by omega) (by omega),template_period]
  refine ⟨m,eq,?_⟩
  have a₀ : legal n (reference n) := BandRepair.repaired_legal n hn
  have a₁ : legal N (reference N) := BandRepair.repaired_legal N (by unfold N host;omega)
  have b₁ : legal N (rep n f k) := (repeat_phases hn ok nw k).2.1
  have d : rep n f k y.1 y.2 ≠ reference N y.1 y.2 ↔ f p.1 p.2 ≠ reference n p.1 p.2 := by
    have h := repeat_mem (k:=k) (N:=N) hn ok nw (Nat.le_refl _) (by unfold N host;omega) y
    rw [changeSet_mem b₁ a₁,and_iff_right m] at h
    rw [h]
    constructor
    · rintro ⟨j,_,q,hq,e⟩
      obtain ⟨_,rfl⟩ := unique (change_mem hq) mp e
      exact ((changeSet_mem ok a₀).mp hq).2
    exact fun v => ⟨i,lt,p,(changeSet_mem ok a₀).mpr ⟨mp,v⟩,rfl⟩
  have := bit ok (cells_mem.mp mp).1 (cells_mem.mp mp).2
  have := bit a₀ (cells_mem.mp mp).1 (cells_mem.mp mp).2
  have := bit b₁ (cells_mem.mp m).1 (cells_mem.mp m).2
  change rep n f k y.1 y.2 = _
  omega

private theorem signs (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) (k : Nat) (q : Point) :
    (q ∈ plus (host n k) (rep n f k) ↔ ∃ i < k, ∃ p ∈ plus n f, stamp n i p = q) ∧
    (q ∈ minus (host n k) (rep n f k) ↔ ∃ i < k, ∃ p ∈ minus n f, stamp n i p = q) := by
  have lift := (repeat_mem (k:=k) (N:=host n k) hn ok nw (Nat.le_refl _) (by unfold host;omega) q).mp
  constructor
  · constructor
    · intro m
      obtain ⟨i,l,p,v,rfl⟩ := lift (List.mem_append.mpr (.inl m))
      have g := cells_mem.mp (change_mem v)
      obtain ⟨_,e,d⟩ := agree hn ok nw l (fits (nw p v))
      have h := extras_mem.mp m
      rw [d,e] at h
      exact ⟨i,l,p,extras_mem.mpr ⟨g.1,g.2,h.2.2⟩,rfl⟩
    rintro ⟨i,l,p,v,rfl⟩
    obtain ⟨m,e,d⟩ := agree hn ok nw l (fits (nw p (List.mem_append.mpr (.inl v))))
    rw [extras_mem,d,e]
    exact ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,(extras_mem.mp v).2.2⟩
  constructor
  · intro m
    obtain ⟨i,l,p,v,rfl⟩ := lift (List.mem_append.mpr (.inr m))
    have g := cells_mem.mp (change_mem v)
    obtain ⟨_,e,d⟩ := agree hn ok nw l (fits (nw p v))
    have h := holes_mem.mp m
    rw [d,e] at h
    exact ⟨i,l,p,holes_mem.mpr ⟨g.1,g.2,h.2.2⟩,rfl⟩
  rintro ⟨i,l,p,v,rfl⟩
  obtain ⟨m,e,d⟩ := agree hn ok nw l (fits (nw p (List.mem_append.mpr (.inr v))))
  rw [holes_mem,d,e]
  exact ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,(holes_mem.mp v).2.2⟩

private theorem edge (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) (lt : i<k)
    (mp : p ∈ plus n f) (e : Active n f p q) :
    Active (host n k) (rep n f k) (stamp n i p) (stamp n i q) := by
  let N := host n k
  let g := rep n f k
  obtain ⟨z,⟨_,v,u⟩,s,t,r,w⟩ := e
  have a := nw p (List.mem_append.mpr (.inl mp))
  unfold NW at a
  unfold sees at s t
  obtain ⟨m,b,d⟩ := agree hn ok nw lt (p:=z) (by unfold zone;omega)
  refine ⟨stamp n i z,⟨m,?_,?_⟩,?_,?_,?_,?_⟩
  · unfold unionBoard
    rw [b,d]
    exact v
  · have h := Nat.mul_le_mul_left n (Nat.le_of_lt lt)
    have same (x y : Nat) (hx : x≤2) (hy : y≤2) :
        window (unionBoard N g) N (stamp n i z).1 (stamp n i z).2 x y =
          window (unionBoard n f) n z.1 z.2 x y := by
      let a : Point := (z.1+x-1,z.2+y-1)
      obtain ⟨_,er,ef⟩ := agree hn ok nw lt (p:=a) (by simp only [zone,a];omega)
      unfold window pad
      split
      · rename_i t'
        simp only [N,stamp,host] at t'
        omega
      rw [ite_eq_right (by omega)]
      simp only [stamp]
      rw [show z.1+10*(n*i)+x-1=(stamp n i a).1 by simp only [stamp,a];omega,
        show z.2+10*(n*i)+y-1=(stamp n i a).2 by simp only [stamp,a];omega]
      unfold unionBoard
      unfold g
      rw [ef,er]
    have sp (x : Nat) (l : 1≤x) (r : x+1<n) :
        span (host n k) (x+10*(n*i)) = span n x := by
      simp [span,show x≠0 by omega,r,show x+10*(n*i)+1<host n k by unfold host;omega]
    have ay : around (window (unionBoard N g) N (stamp n i z).1 (stamp n i z).2) =
        around (window (unionBoard n f) n z.1 z.2) := by
      unfold around
      rw [same 0 0 (by decide) (by decide),same 1 0 (by decide) (by decide),
        same 2 0 (by decide) (by decide),same 0 1 (by decide) (by decide),
        same 2 1 (by decide) (by decide),same 0 2 (by decide) (by decide),
        same 1 2 (by decide) (by decide),same 2 2 (by decide) (by decide)]
    rw [ay]
    simp only [stamp,sp z.1 (by omega) (by omega),sp z.2 (by omega) (by omega)]
    exact u
  · simp only [stamp,sees];omega
  · simp only [stamp,sees];omega
  · rw [b]
    exact r.imp_right (congrArg _)
  rw [d]
  exact w.imp_right (congrArg _)

theorem repeat_active (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p)
    (act : ∀ q ∈ minus n f, near (plus n f) (Active n f) (fun _ => True) q)
    (mat : Nonempty (Matching (plus n f) (minus n f) (Active n f) 0)) (k : Nat) :
    let N := n+20*(n*k)
    let g := copies n N f k
    (∀ q ∈ minus N g, near (plus N g) (Active N g) (fun _ => True) q) ∧
      Nonempty (Matching (plus N g) (minus N g) (Active N g) 0) := by
  classical
  let N := host n k
  let g := rep n f k
  have s := signs hn ok nw k
  constructor
  · intro y m
    obtain ⟨i,l,q,h,rfl⟩ := (s y).2.mp m
    obtain ⟨p,mp,_,a⟩ := act q h
    exact ⟨_,(s _).1.mpr ⟨i,l,p,mp,rfl⟩,trivial,edge hn ok nw l mp a⟩
  obtain ⟨M⟩ := mat
  obtain ⟨F,v,inj⟩ := M.full
  have src (y : Point) (m : y ∈ plus N g) :
      ∃ a : Nat × Point, a.1<k ∧ a.2 ∈ plus n f ∧ stamp n a.1 a.2=y := by
    obtain ⟨i,l,p,h,u⟩ := (s y).1.mp m
    exact ⟨(i,p),l,h,u⟩
  let read (y : Point) := if h : y ∈ plus N g then Classical.choose (src y h) else (0,(0,0))
  have take (y : Point) (m : y ∈ plus N g) :
      (read y).1<k ∧ (read y).2 ∈ plus n f ∧ stamp n (read y).1 (read y).2=y := by
    unfold read
    rw [dite_eq_left m]
    exact Classical.choose_spec (src y m)
  let G (y : Point) := stamp n (read y).1 (F (read y).2)
  refine ⟨⟨fun y => some (G y),?_,?_,?_⟩⟩
  · intro y m z eq
    obtain rfl := Option.some.inj eq
    obtain ⟨l,b,d⟩ := take y m
    obtain ⟨h,e⟩ := v _ b
    have a := edge hn ok nw l b e
    rw [d] at a
    exact ⟨(s _).2.mpr ⟨_,l,_,h,rfl⟩,a⟩
  · intro x m y u z e t
    obtain ⟨_,a,b⟩ := take x m
    obtain ⟨_,c,d⟩ := take y u
    have inside (p : Point) (mp : p ∈ plus n f) : F p ∈ cells n :=
      change_mem (n:=n) (f:=f) (g:=reference n) (List.mem_append.mpr (.inr (v p mp).1))
    obtain ⟨li,eq⟩ := unique (inside _ a) (inside _ c) (Option.some.inj (e.trans t.symm))
    rw [li,inj _ a _ c eq] at b
    exact b.symm.trans d
  simp [count,select]

end GuardStrips.SquareHall.Layer
