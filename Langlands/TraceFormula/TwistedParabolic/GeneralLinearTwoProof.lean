import Langlands.TraceFormula.TwistedParabolic.GeneralLinearTwoStatement
import Langlands.TraceFormula.TwistedParabolic.SingleRootProof

/-! # Twisted standard parabolics, signs and cutoffs on split GL₂ -/

universe u

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme Aubert.General.RationalPointFamily.GL

/-- The single-root table and the upper triangular minimal parabolic of split GL₂. -/
theorem generalLinearTwo : GeneralLinearTwoStatement.{u} := by
  intro F _
  have hG := isConnectedReductive_generalLinear F (Fin 2)
  have hi := GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin 2) F
  have hν := upperCocharacter_generic F 2
  constructor
  · apply singleRootTable_of_simpleRelativeRoots_eq_singleton hG hi hν
    rw [GeneralLinear.simpleRelativeRoots_diagonalTorus F _ (upperCocharacter_strictAnti F 2)]
    apply Set.range_eq_singleton
    intro a
    rw [show a = 0 by omega]
  · intro S x
    rw [(standardParabolicEndpoints F _ hG _ _ hi _ hν).1, upperCocharacter,
      GeneralLinear.cocharacterOfWeights_comp_diagonalTorus,
      GeneralLinear.parabolic_diagonalCocharacter, GeneralLinear.mem_blockParabolic]
    constructor
    · exact fun h => h 1 0 (by decide)
    · intro h a b hab
      have ha : a = 1 := by omega
      have hb : b = 0 := by omega
      rwa [ha, hb]

end Langlands.TraceFormula.TwistedParabolic
