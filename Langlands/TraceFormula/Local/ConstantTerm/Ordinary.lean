import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.Endoscopy.TwistedSpaceExamples

/-! # The constant term in the untwisted case -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy

universe u w

namespace IwasawaChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- The twisted Levi chart of the untwisted case: `G` and `M` act on themselves by left and
right multiplication (`TwistedSpace.ordinary`) and `j = i`. -/
def ordinaryChart (I : IwasawaChart G M) :
    LeviChart (TwistedSpace.ordinary G) (TwistedSpace.ordinary M) where
  toIwasawaChart := I
  ambient := TwistedSpace.ordinary_isTopological G
  leviTopological := TwistedSpace.ordinary_isTopological M
  j := I.i
  left m y := map_mul I.i m y
  right y m := map_mul I.i y m
  product := I.levi
  stable y g := by
    have had : (TwistedSpace.ordinary G).ad (I.i y) g = I.i y * g * (I.i y)⁻¹ := by
      change ((TwistedSpace.ordinary G).chart (I.i y)).symm (I.i y * g) = _
      rw [Equiv.symm_apply_eq]
      change I.i y * g = I.i y * g * (I.i y)⁻¹ * I.i y
      group
    rw [had]
    constructor
    · intro h
      simpa [mul_assoc] using I.normal y⁻¹ _ h
    · exact I.normal y g

end IwasawaChart

end Langlands.TraceFormula.Local.ConstantTerm
