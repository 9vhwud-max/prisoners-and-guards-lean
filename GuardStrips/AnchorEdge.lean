import GuardStrips.RigidWindow

namespace GuardStrips.Pressure

/-- The first two board rows alone obey the stronger original edge cap.
This is not the ordinary five-site bound of the periodic extension. -/
def Edge (t : Rigid.Tile) : Prop :=
  ∀ k : Fin 5, let m : Nat := (7 <<< k.val) >>> 1;
    Rigid.bit t.c k.val = 1 → Rigid.pc (t.c &&& m) + Rigid.pc (t.d &&& m) ≤ 3

instance (t : Rigid.Tile) : Decidable (Edge t) := by unfold Edge; infer_instance

end GuardStrips.Pressure
