import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryInduction
import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedLevel

/-! # Varying unitary induction and compact tests -/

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

open scoped CompactlySupported

/-- The torus point over the given real parameter. -/
def unitaryAt := galleryUnitary (parameterScheme χ)
  (parameterScheme_isConnectedReductive χ M.hG) M.z

/-- Completed normalized induction in fixed compact coordinates. -/
structure Action (x : GalleryVertex χ) where
  ρ : GalleryParameter (parameterScheme χ) →
    Representation ℂ (rationalPoints G) (Completion (M.model x))
  induced : ∀ t, M.IsInduced x (M.unitaryAt t) (ρ t)
  continuous : ∀ t v, Continuous fun g => ρ t g v

variable {M} {x : GalleryVertex χ}

/-- The integrated operator of a compactly supported continuous test. -/
def Action.integrate (A : M.Action x) (vol : Measure (rationalPoints G))
    [IsFiniteMeasureOnCompacts vol] (f : C_c(rationalPoints G, ℂ))
    (t : GalleryParameter (parameterScheme χ)) :=
  FixedLevel.integrated (A.induced t).1 (A.continuous t) vol f

end GalleryModels
end

open scoped CompactlySupported

/-- The action is constant on fibers of the torus map. Smooth vectors have
jointly locally constant translates in the group variable and analytic
parameter dependence, also after integration against any compact test. -/
def GalleryActionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (M : GalleryModels.{u,uV} χ) (x : GalleryVertex χ),
    Nonempty (M.Action x) ∧ Subsingleton (M.Action x) ∧ ∀ A : M.Action x,
      (∀ t t', M.unitaryAt t = M.unitaryAt t' → A.ρ t = A.ρ t') ∧
      (∀ t t' (k : M.K), A.ρ t k.val = A.ρ t' k.val) ∧
      ∀ v : M.model x, IsLocallyConstant (fun g t => A.ρ t g v) ∧
        (∀ g, AnalyticOnNhd ℝ (fun t => A.ρ t g v) Set.univ) ∧
        ∀ (vol : Measure (rationalPoints G)) [IsFiniteMeasureOnCompacts vol]
          (f : C_c(rationalPoints G, ℂ)),
          AnalyticOnNhd ℝ (fun t => A.integrate vol f t v) Set.univ

end Langlands.TraceFormula.Ordinary.WeightedCharacter
