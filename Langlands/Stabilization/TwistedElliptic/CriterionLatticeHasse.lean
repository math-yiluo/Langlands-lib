import Langlands.Stabilization.TwistedElliptic.CriterionTensorShapiro
import Langlands.Stabilization.TwistedElliptic.CriterionUnramifiedTensor
import Langlands.Stabilization.TwistedElliptic.CriterionIdeleInjection
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.IdeleDecomposition

/-! # Local detection in degree two for units tensored with a lattice -/

noncomputable section
universe u

open CategoryTheory Limits NumberField IsDedekindDomain
open scoped MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open ClassFieldTheory.Global ClassFieldTheory.Local FundamentalClass Tate Shapiro GaloisCohomology
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The map on units at an infinite place, with source restricted to the stabilizer. -/
def infiniteUnitsLocalization (F : Type u) [Field F] [Algebra F E] (w : InfinitePlace E) :
    Rep.res (MulAction.stabilizer Gal(E/F) w).subtype (unitsRepresentation F E) ⟶
      infiniteLocalRepresentation F w :=
  (Rep.resFunctor (MulAction.stabilizer Gal(E/F) w).subtype).map (principalIdeleCoefficients F E) ≫
    infiniteLocalProjection F w

omit [NumberField F] in
theorem infiniteUnitsLocalization_apply (w : InfinitePlace E) (x : Eˣ) :
    (infiniteUnitsLocalization F w).hom (Additive.ofMul x) =
      Additive.ofMul (Units.map (algebraMap E w.Completion).toMonoidHom x) :=
  congrArg Additive.ofMul (Units.ext (ideleInfiniteCoordinate_unitEmbedding w x))

/-- For one finite decomposition group with no fixed vectors, simultaneous
vanishing at every completion implies global vanishing in degree two. -/
def LatticeHasseStatement : Prop :=
  ∀ {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
    [_hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal]
    (wi : InfinitePlace F → InfinitePlace E), (∀ v, (wi v).comap (algebraMap F E) = v) →
    ∀ (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) [Module.Free IntegralScalar.{u} X]
      [Module.Finite IntegralScalar.{u} X] (v₀ : HeightOneSpectrum (𝓞 F)),
    (∀ x : X, (∀ d : CompletionGalois v₀ (wf v₀), X.ρ (decompositionHom v₀ (wf v₀) d) x = x) →
      x = 0) →
    ∀ c : groupCohomology (unitsRepresentation F E ⊗ X) 2,
      (∀ v, groupCohomology.map (decompositionHom v (wf v))
        (tensorResMap _ X (unitsLocalization v (wf v))) 2 c = 0) →
      (∀ v, groupCohomology.map (MulAction.stabilizer Gal(E/F) (wi v)).subtype
        (tensorResMap _ X (infiniteUnitsLocalization F (wi v))) 2 c = 0) →
      c = 0

variable [IsGalois F E] (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
  [hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal] (wi : InfinitePlace F → InfinitePlace E)
  (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) [Module.Free IntegralScalar.{u} X]
  [Module.Finite IntegralScalar.{u} X]

private theorem finite_exceptions :
    {i | ¬ IsZero (groupCohomology (ideleIntegralBlock wf wi i ⊗ X) 2)}.Finite := by
  refine ((finite_setOf_ramified_wf wf).image Sum.inl |>.union
    (Set.finite_range (Sum.inr : InfinitePlace F → _))).subset ?_
  rintro (v | v) hv
  · refine Or.inl ⟨v, fun he => hv ?_, rfl⟩
    let d := decompositionHom v (wf v)
    let U := localUnitsRepresentation v (wf v)
    let _ : Module.Free IntegralScalar.{u} (Rep.res d X) := inferInstanceAs (Module.Free _ X)
    have := isIso_tensorShapiro d U X (decompositionHom_injective v (wf v)) 2
    exact (unramified_tensor_two v (wf v) he (Rep.res d X)).of_iso
      (asIso (groupCohomology.map d (tensorResMap d X (coindEvalOf d U)) 2))
  · exact Or.inr ⟨v, rfl⟩

/-- Degree-two idèle classes with lattice coefficients are determined by
their images at one chosen extension of each place. -/
theorem idele_tensor_two_zero (hwi : ∀ v, (wi v).comap (algebraMap F E) = v)
    (c : groupCohomology (relativeIdeleRepresentation F E ⊗ X) 2)
    (hf : ∀ v, groupCohomology.map (decompositionHom v (wf v))
      (tensorResMap _ X (ideleLocalProjection v (wf v))) 2 c = 0)
    (hi : ∀ v, groupCohomology.map (MulAction.stabilizer Gal(E/F) (wi v)).subtype
      (tensorResMap _ X (infiniteLocalProjection F (wi v))) 2 c = 0) : c = 0 := by
  refine ((isRestrictedProduct_ideleBlock wf wi hwi).tensorRight X).eq_zero_of_map_eq_zero
    1 (finite_exceptions wf wi X) c ?_
  rintro (v | v)
  · exact tensor_block_zero _ _ X (decompositionHom_injective v (wf v))
      (ideleLocalProjection v (wf v)) 2 c (hf v)
  · exact tensor_block_zero _ _ X (Subgroup.subtype_injective _)
      (infiniteLocalProjection F (wi v)) 2 c (hi v)

set_option maxHeartbeats 800000 in
theorem latticeHasse : LatticeHasseStatement.{u} := by
  intro F E _ _ _ _ _ _ wf _ wi hwi X _ _ v₀ hX c hf hi
  apply ideleLatticeInjection v₀ (wf v₀) X hX
  rw [map_zero]
  apply idele_tensor_two_zero wf wi X hwi
  · intro v
    rw [← ConcreteCategory.comp_apply, map_tensor_comp,
      principalIdeleCoefficients_comp_ideleLocalProjection]
    exact hf v
  · intro v
    rw [← ConcreteCategory.comp_apply, map_tensor_comp]
    exact hi v

end Langlands.Stabilization.TwistedElliptic.Adelic
