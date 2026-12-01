import Langlands.TraceFormula.DivisionAlgebraAwayScalars
import Langlands.TraceFormula.NormOneTwoFinitePlaceSplit
import Langlands.TraceFormula.MatchingNormOneCentralizers

/-! # The common norm-one adelic group outside the division places

The away isomorphism `DivisionAlgebraAwayCharts.awayHomeomorph` identifies the canonical
positive subgroups of the two full away groups. This module passes to the quotients by these
subgroups, realized as the norm-one away groups, and proves that the resulting isomorphism
commutes with the norm-one projections.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

section Generic

variable {F : Type} [Field F] [NumberField F]
  {H G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p₁ p₂ : Langlands.Global.FinitePlace F}
  (e : awayTwoFinitePlaces F H p₁ p₂ ≃ₜ* awayTwoFinitePlaces F G p₁ p₂)
  (he : ∀ x : awayTwoFinitePlaces F H p₁ p₂,
    (e x).val ∈ RestrictionSplitCentre.canonicalSubgroup F G ↔
      x.val ∈ RestrictionSplitCentre.canonicalSubgroup F H)
  (qH : CanonicalNormOneProjection F H) (qG : CanonicalNormOneProjection F G)

include he in
/-- An isomorphism of away groups that identifies the canonical positive subgroups carries the
kernel of one norm-one projection onto the kernel of the other. -/
theorem normOneAwayProjection_eq_one_iff_of_canonical (x : awayTwoFinitePlaces F H p₁ p₂) :
    normOneAwayProjection F H p₁ p₂ qH x = 1 ↔ normOneAwayProjection F G p₁ p₂ qG (e x) = 1 := by
  have hl : normOneAwayProjection F H p₁ p₂ qH x = 1 ↔
      x.val ∈ RestrictionSplitCentre.canonicalSubgroup F H := by
    change x ∈ (normOneAwayProjection F H p₁ p₂ qH).toMonoidHom.ker ↔ _
    rw [normOneAwayProjection_ker]
    rfl
  have hr : normOneAwayProjection F G p₁ p₂ qG (e x) = 1 ↔
      (e x).val ∈ RestrictionSplitCentre.canonicalSubgroup F G := by
    change e x ∈ (normOneAwayProjection F G p₁ p₂ qG).toMonoidHom.ker ↔ _
    rw [normOneAwayProjection_ker]
    rfl
  rw [hl, hr, he x]

/-- The isomorphism of norm-one away groups induced by an isomorphism of away groups that
identifies the canonical positive subgroups. -/
def normOneAwayEquivOfCanonical :
    normOneAwayTwoFinitePlaces F H p₁ p₂ ≃ₜ* normOneAwayTwoFinitePlaces F G p₁ p₂ :=
  continuousMulEquivOfSplitProjections e
    (normOneAwayProjection F H p₁ p₂ qH) (normOneAwayProjection F G p₁ p₂ qG)
    (normOneAwayProjection_eq_one_iff_of_canonical e he qH qG)
    (normOneAwayInclusion F H p₁ p₂) (normOneAwayInclusion F G p₁ p₂)
    (normOneAwayProjection_inclusion F H p₁ p₂ qH) (normOneAwayProjection_inclusion F G p₁ p₂ qG)

/-- The induced isomorphism is the given one followed by the norm-one projection. -/
theorem normOneAwayEquivOfCanonical_apply (y : normOneAwayTwoFinitePlaces F H p₁ p₂) :
    normOneAwayEquivOfCanonical e he qH qG y =
      normOneAwayProjection F G p₁ p₂ qG (e (normOneAwayInclusion F H p₁ p₂ y)) :=
  rfl

/-- The induced isomorphism commutes with the norm-one projections of the away groups. -/
theorem normOneAwayEquivOfCanonical_projection (x : awayTwoFinitePlaces F H p₁ p₂) :
    normOneAwayEquivOfCanonical e he qH qG (normOneAwayProjection F H p₁ p₂ qH x) =
      normOneAwayProjection F G p₁ p₂ qG (e x) := by
  rw [normOneAwayEquivOfCanonical_apply]
  let y := normOneAwayInclusion F H p₁ p₂ (normOneAwayProjection F H p₁ p₂ qH x)
  have hy : normOneAwayProjection F H p₁ p₂ qH (y * x⁻¹) = 1 := by
    rw [map_mul, map_inv]
    change normOneAwayProjection F H p₁ p₂ qH (normOneAwayInclusion F H p₁ p₂ _) * _ = 1
    rw [normOneAwayProjection_inclusion F H p₁ p₂ qH, mul_inv_cancel]
  have h := (normOneAwayProjection_eq_one_iff_of_canonical e he qH qG (y * x⁻¹)).mp hy
  rw [map_mul, map_inv, map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- The inverse of the induced isomorphism commutes with the norm-one projections. -/
theorem normOneAwayEquivOfCanonical_symm_projection (x : awayTwoFinitePlaces F G p₁ p₂) :
    (normOneAwayEquivOfCanonical e he qH qG).symm (normOneAwayProjection F G p₁ p₂ qG x) =
      normOneAwayProjection F H p₁ p₂ qH (e.symm x) := by
  rw [ContinuousMulEquiv.symm_apply_eq, normOneAwayEquivOfCanonical_projection,
    ContinuousMulEquiv.apply_symm_apply]

end Generic

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] [Nontrivial A] {n : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance normOneAwayMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance normOneAwayMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F}

/-- The isomorphism of the norm-one away groups induced by the away isomorphism. -/
def normOneAwayHomeomorph (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G) :
    normOneAwayTwoFinitePlaces F D p₁ p₂ ≃ₜ* normOneAwayTwoFinitePlaces F G p₁ p₂ :=
  normOneAwayEquivOfCanonical C.awayHomeomorph
    (C.awayHomeomorph_mem_canonicalSubgroup_iff hn hD hdiv) qD qG

/-- The induced isomorphism commutes with the norm-one projections of the away groups. -/
theorem normOneAwayHomeomorph_projection (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hn : 0 < n)
    (hD : IsConnectedReductive D) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G)
    (x : awayTwoFinitePlaces F D p₁ p₂) :
    C.normOneAwayHomeomorph hn hD hdiv qD qG (normOneAwayProjection F D p₁ p₂ qD x) =
      normOneAwayProjection F G p₁ p₂ qG (C.awayHomeomorph x) :=
  normOneAwayEquivOfCanonical_projection C.awayHomeomorph
    (C.awayHomeomorph_mem_canonicalSubgroup_iff hn hD hdiv) qD qG x

/-- The inverse of the induced isomorphism commutes with the norm-one projections. -/
theorem normOneAwayHomeomorph_symm_projection (C : DivisionAlgebraAwayCharts A n p₁ p₂)
    (hn : 0 < n) (hD : IsConnectedReductive D) (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (qD : CanonicalNormOneProjection F D) (qG : CanonicalNormOneProjection F G)
    (x : awayTwoFinitePlaces F G p₁ p₂) :
    (C.normOneAwayHomeomorph hn hD hdiv qD qG).symm (normOneAwayProjection F G p₁ p₂ qG x) =
      normOneAwayProjection F D p₁ p₂ qD (C.awayHomeomorph.symm x) :=
  normOneAwayEquivOfCanonical_symm_projection C.awayHomeomorph
    (C.awayHomeomorph_mem_canonicalSubgroup_iff hn hD hdiv) qD qG x

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
