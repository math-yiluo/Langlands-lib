import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryOperators
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Normalized parabolic induction in the completed gallery picture -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel UniformSpace

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open Aubert.General Induction Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviContinuation
open DynamicCommonLeviCompact DynamicCommonLeviStructuralComparison
open ActualCommonLeviTensor UnramifiedOperatorFamily StandardIntertwining
open DynamicCommonLeviPresentations

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

open ActualCommonLeviV3

open ActualConjugateLeviCoherence (LeviNormalization)

open DynamicCommonLeviPairPoleClearing

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

namespace GalleryModels

variable {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (M : GalleryModels.{u,uV} χ)
  (x : GalleryVertex χ) (z : unitaryUnramifiedCharacters (normCharacters χ))

/-- Normalized induction of the actual twisted Levi representation. -/
abbrev induced :=
  (normalizedInductionFunctor (commonDecomposition χ x.val x.property) (radical_isClosed x.val)).obj
    (twistObject χ (unitaryParameter χ z) M.A)

/-- Restrict sections to the Iwasawa compact, retaining its right action. -/
def compactRestriction :=
  unramifiedNormalizedInductionCompactEquiv (commonDecomposition χ x.val x.property) M.K
    (radical_isClosed x.val) (DynamicOppositeCanonicalScalar.parabolic_isClosed x.val)
    M.hK (M.hPK x) (leviNormCharacters χ)
    (fun a => (DynamicOppositeCanonicalScalar.normCharacters_continuous χ a).comp
      (parameterHomeomorph χ).symm.continuous)
    (commonProjection_continuous χ x.val x.property)
    (parameterTransport χ (unitaryParameter χ z)) M.A

/-- The compact restriction with the Haar probability norm. -/
def realize : M.induced x z ≃ₗ[ℂ] M.model x :=
  (M.compactRestriction x z).toLinearEquiv.trans
    (toNormed (commonDecomposition χ x.val x.property) M.K M.hK M.A M.B)

/-- Isometric extension of the actual induced action in these coordinates. -/
def IsInduced (ρ : Representation ℂ (rationalPoints G) (Completion (M.model x))) : Prop :=
  (∀ g y, ‖ρ g y‖ = ‖y‖) ∧
    ∀ g (v : M.induced x z), ρ g (M.realize x z v) =
      (M.realize x z ((M.induced x z).representation g v) : Completion (M.model x))

end GalleryModels
end

/-- Each unitary twist acts on the common completion. Its open fixed spaces
are finite-dimensional and lie in the original model. On the Iwasawa compact
all twists give exactly the same operators. -/
def GalleryInductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (M : GalleryModels.{u,uV} χ) (x : GalleryVertex χ)
    (z : unitaryUnramifiedCharacters (normCharacters χ)),
    (M.induced x z).IsAdmissible ∧ (∃! ρ, M.IsInduced x z ρ) ∧
    ∀ ρ, M.IsInduced x z ρ →
      (∀ y, Continuous fun g => ρ g y) ∧
      (∀ J : OpenSubgroup (rationalPoints G),
        FiniteDimensional ℂ (fixedVectors ρ J.toSubgroup) ∧
        ∀ y ∈ fixedVectors ρ J.toSubgroup, ∃ v : M.model x, (v : Completion (M.model x)) = y) ∧
      ∀ z' ρ', M.IsInduced x z' ρ' → ∀ k : M.K, ρ k.val = ρ' k.val

end Langlands.TraceFormula.Ordinary.WeightedCharacter
