import GuardStrips.SquareHall
import GuardStrips.HallFinite

/-! Genuine short-range injections. The strict form allows any single
prescribed target to be left entirely free. -/
namespace GuardStrips.SquareHall
open Rings Hall

theorem matching (n : Nat) (hn : 1 ≤ n) (f g : Field) (ok : legal n f) (refok : legal n g) :
    Nonempty (Matching (holes n f g) (extras n f g) close (Digits.square n - total n f)) :=
  hall (holes_nodup n f g) (extras_nodup n f g) (condition n hn f g ok refok)

variable {n : Nat} {f g : Field}

theorem optimal_matching (hn : 1 ≤ n) (ok : legal n f) (refok : legal n g)
    (opt : total n f = Digits.square n) :
    Nonempty (Matching (holes n f g) (extras n f g) close 0) :=
  hall (holes_nodup n f g) (extras_nodup n f g) (optimal_condition hn ok refok opt)

/-- A uniform budget against every legal reference is equivalent to an
ordinary population deficit bound. For necessity one reference suffices:
take any legal board attaining the optimum. -/
theorem matching_iff (hn : 1 ≤ n) (ok : legal n f) (d : Nat) :
    Digits.square n ≤ total n f + d ↔
    ∀ g, legal n g → Nonempty (Matching (holes n f g) (extras n f g) close d) := by
  constructor
  · intro low g refok
    apply hall (holes_nodup n f g) (extras_nodup n f g)
    intro p
    have := condition n hn f g ok refok p
    omega
  · intro all
    obtain ⟨g,refok,opt⟩ := (exact_square n hn).2
    obtain ⟨m⟩ := all g refok
    have := m.length_le (holes_nodup n f g)
    have := balance ok refok
    omega

theorem Strict.avoid (h : Strict n f g) (q : Point) :
    Condition (holes n f g) (select (extras n f g) (fun z => z ≠ q)) close 0 := by
  intro p
  by_cases pos : 0 < count (holes n f g) p
  · have strict := h p pos
    let a (z : Point) := z = q
    have sub : select (extras n f g) a ⊆ [q] :=
      fun _ hz => List.mem_singleton.mpr (mem_select.mp hz).2
    have len : (select (extras n f g) a).length ≤ 1 :=
      (select_nodup (extras_nodup n f g) a).length_le_of_subset sub
    have b := count_le (select (extras n f g) a) (near (holes n f g) close p)
    have c := count_split (extras n f g) a (near (holes n f g) close p)
    unfold a at *
    simp only [Ne] at *
    omega
  omega

/-- The matching may depend on the excluded point. -/
theorem Strict.injection (h : Strict n f g) (q : Point) :
    ∃ F : Point → Point, (∀ x ∈ holes n f g, F x ∈ extras n f g ∧ F x ≠ q ∧ close x (F x)) ∧
      (∀ x ∈ holes n f g, ∀ z ∈ holes n f g, F x = F z → x = z) := by
  obtain ⟨F,valid,inj⟩ := perfect (holes_nodup n f g)
    (select_nodup (extras_nodup n f g) _) (h.avoid q)
  refine ⟨F,?_,inj⟩
  intro x hx
  obtain ⟨mem,edge⟩ := valid x hx
  obtain ⟨inE,free⟩ := mem_select.mp mem
  exact ⟨inE,free,edge⟩

end GuardStrips.SquareHall
