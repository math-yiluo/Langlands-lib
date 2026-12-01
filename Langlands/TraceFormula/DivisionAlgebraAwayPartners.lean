import Langlands.TraceFormula.DivisionAlgebraAwayConjugator
import Langlands.TraceFormula.NormOneAwayComparison
import Langlands.TraceFormula.ChartedNormOneDecomposition

/-!
# Away coordinates of partner rational points

For rational points `z = P(r)` of `GL_n` and `z' = P(r')` of the unit group of an algebra,
and an element `h` of the away group conjugating the away component of `r` to the image of
the away component of `r'`, the norm-one projection of `h` conjugates the away coordinate of
`z` to the image of the away coordinate of `z'` under the isomorphism of norm-one away
groups.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

private theorem monoidHom_map_conj {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (h a : X) :
    f (h⁻¹ * a * h) = (f h)⁻¹ * f a * f h := by
  rw [map_mul, map_mul, map_inv]

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A] {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance awayPartnersMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance awayPartnersMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F}

/-- The norm-one projection of an away conjugator for `r`, `r'` conjugates the away
coordinate of `P(r)` to the image of the away coordinate of `P(r')`. -/
theorem normOneAwayHomeomorph_symm_conj_awayFactor
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G)
    (hne : p₁ ≠ p₂) (h : awayTwoFinitePlaces F G p₁ p₂)
    (r z : RationalGroupPoints F G) (r' z' : RationalGroupPoints F D) (P : F[X])
    (hz : (GeneralLinearGroupPoints.rationalEquiv F n z).val =
      aeval (GeneralLinearGroupPoints.rationalEquiv F n r).val P)
    (hz' : (finiteAlgebraRationalUnit z' : A) = aeval (finiteAlgebraRationalUnit r' : A) P)
    (hr : h⁻¹ * awayTwoFinitePlaceProjection F G p₁ p₂ hne (rational F G r) * h =
      C.awayHomeomorph (awayTwoFinitePlaceProjection F D p₁ p₂ hne (rational F D r'))) :
    (C.normOneAwayHomeomorph hn hD hdiv qD qG).symm
        ((normOneAwayProjection F G p₁ p₂ qG h)⁻¹ *
          normOneAwayFactor F G p₁ p₂ qG hne (rationalNormOne F G z) *
          normOneAwayProjection F G p₁ p₂ qG h) =
      normOneAwayFactor F D p₁ p₂ qD hne (rationalNormOne F D z') := by
  have e := C.conj_awayProjection_rational_aeval hne h r z r' z' P hz hz' hr
  let π := normOneAwayProjection F G p₁ p₂ qG
  have e₁ : π (h⁻¹ * awayTwoFinitePlaceProjection F G p₁ p₂ hne (rational F G z) * h) =
      (π h)⁻¹ * π (awayTwoFinitePlaceProjection F G p₁ p₂ hne (rational F G z)) * π h :=
    monoidHom_map_conj π.toMonoidHom h _
  have e₂ : π (awayTwoFinitePlaceProjection F G p₁ p₂ hne (rational F G z)) =
      normOneAwayFactor F G p₁ p₂ qG hne (rationalNormOne F G z) :=
    (normOneAwayFactor_rationalNormOne qG hne z).symm
  have e₃ : π (C.awayHomeomorph (awayTwoFinitePlaceProjection F D p₁ p₂ hne (rational F D z'))) =
      C.normOneAwayHomeomorph hn hD hdiv qD qG
        (normOneAwayFactor F D p₁ p₂ qD hne (rationalNormOne F D z')) := by
    rw [normOneAwayFactor_rationalNormOne qD hne z']
    exact (C.normOneAwayHomeomorph_projection hn hD hdiv qD qG _).symm
  have e₄ : (π h)⁻¹ * normOneAwayFactor F G p₁ p₂ qG hne (rationalNormOne F G z) * π h =
      C.normOneAwayHomeomorph hn hD hdiv qD qG
        (normOneAwayFactor F D p₁ p₂ qD hne (rationalNormOne F D z')) := by
    rw [← e₂, ← e₁, e]
    exact e₃
  rw [e₄, ContinuousMulEquiv.symm_apply_apply]

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
