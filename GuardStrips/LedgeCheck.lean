import GuardStrips.Ledge

namespace GuardStrips.Ledge

theorem right : test false = true := by native_decide
theorem left : test true = true := by native_decide

end GuardStrips.Ledge
