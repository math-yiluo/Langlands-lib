import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryAction

/-! # Central characters in a unitary gallery -/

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
  {Z : Subgroup (rationalPoints G)} (hZM : Z ≤ levi χ)

/-- The real logarithmic exponent of the imaginary twist on a central point. -/
def centralFrequency (z : Z) : GalleryParameter (parameterScheme χ) →L[ℝ] ℝ :=
  (-Real.log (LocalField.residueCardinality F : ℝ)) •
    galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ M.hG)
      (Additive.ofMul (rationalValuationImageProjection (parameterScheme χ)
        ((parameterHomeomorph χ).symm ⟨z.val, hZM z.property⟩)))

/-- The subspace of real parameter directions annihilating the central subgroup. -/
def centralDirections : Submodule ℝ (GalleryParameter (parameterScheme χ)) :=
  ⨅ z : Z, LinearMap.ker (M.centralFrequency hZM z).toLinearMap

/-- The central character of the inducing representation at the base point. -/
def CentralAtBase (ζ : Z →* Circle) : Prop :=
  ∀ (z : Z) (v : M.A), (twistObject χ (unitaryParameter χ M.z) M.A).representation
    ⟨z.val, hZM z.property⟩ v = (ζ z : ℂ) • v

end GalleryModels
end

/-- A central subgroup lies in the common Levi. Its character on normalized
induction changes by the exponential of the logarithmic exponent. The
real directions preserving the central twist along entire lines are the
joint kernel of the corresponding linear forms. -/
def GalleryCentralStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (M : GalleryModels.{u,uV} χ) (Z : Subgroup (rationalPoints G)),
    Z ≤ Subgroup.center (rationalPoints G) → ∃ hZM : Z ≤ levi χ,
      (∀ t, t ∈ M.centralDirections hZM ↔ ∀ (s : ℝ) (z : Z),
        let g := (parameterHomeomorph χ).symm ⟨z.val, hZM z.property⟩
        (M.unitaryAt (s • t)).val g = M.z.val g) ∧
      ∀ ζ : Z →* Circle, M.CentralAtBase hZM ζ →
      ∀ (x : GalleryVertex χ) (A : M.Action x),
        (∀ t (z : Z) y, A.ρ t z.val y =
          (Complex.exp (Complex.I * (M.centralFrequency hZM z t : ℂ)) * (ζ z : ℂ)) • y) ∧
        ∀ t ∈ M.centralDirections hZM, ∀ (z : Z) y, A.ρ t z.val y = (ζ z : ℂ) • y

end Langlands.TraceFormula.Ordinary.WeightedCharacter
