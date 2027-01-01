import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryHecke
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GallerySmooth
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryLevel

/-! # Analytic weighted characters of central Hecke tests -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel Langlands.GMFamily UniformSpace

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open Aubert.General Aubert.General.RepresentedParabolic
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

open Filter _root_.Topology

open Langlands.Analysis.OperatorIdeals TraceChambers

open scoped _root_.InnerProductSpace ContDiff
open FixedLevel
open BanachWeight OperatorNormalization
open MeasureTheory.Measure Langlands.QuotientIntegration Langlands.HarishChandraSchwartz
open scoped CompactlySupported

/-- Intrinsic real analyticity on a real parameter subspace. -/
def AnalyticOnParameterSubspace {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (w : Y → ℂ) : Prop := AnalyticOnNhd ℝ w Set.univ

/-- Continue the half-shifted raw weighted trace from the full regular
locus, then restrict it to central-character directions. On this subspace
every lift has the same weighted trace, given also by the trace of the
weighted operator on the level composed with the actual test. -/
def GalleryHeckeWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ parameterScheme χ},
    IsSplitComponent j → ∀ M : GalleryModels.{u,uV} χ, GalleryCompact χ M.K →
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (J : Finset E → GalleryVertex χ)
      (L : StrongDual ℝ a ≃L[ℝ] GalleryParameter (parameterScheme χ)),
    IsRootSet R → IsLeviSpace R a → GalleryArrangement M.hG χ R a J L → ∀ P ∈ parabolics R a,
    ∀ D : ∀ S, M.NormalizedPair (J P) (J S),
    let N := fun S (p : StrongDual ℝ a) => extendUnitary ((D S).U (L p))
    ∀ (A : M.Action (J P))
    (Z : Subgroup (rationalPoints G)) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z),
    Z ≤ Subgroup.center (rationalPoints G) → IsClosed (Z : Set (rationalPoints G)) →
    ∀ hZM : Z ≤ levi χ, M.CentralAtBase hZM ζ.toMonoidHom →
    ∀ (vol : Measure (rationalPoints G)) [IsHaarMeasure vol] [IsMulRightInvariant vol]
      (volZ : Measure Z) [IsHaarMeasure volZ] [volZ.Regular] [IsMulRightInvariant volZ]
      [MeasurableSpace (LeftQuotient Z)] (ν : Measure (LeftQuotient Z)),
    IsCompatible Z vol volZ ν → ∀ f : NonarchimedeanHecke Z ζ,
    (∃ φ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom φ = (f : _ → ℂ)) ∧
    (∃ K : CompactOpenSubgroup (rationalPoints G), K.toSubgroup ≤ M.K.toSubgroup ∧
      IsBiInvariant K.toSubgroup (f : _ → ℂ)) ∧
    ∀ K : CompactOpenSubgroup (rationalPoints G), K.toSubgroup ≤ M.K.toSubgroup →
      IsBiInvariant K.toSubgroup (f : _ → ℂ) →
    let V := fixedVectors (A.ρ 0) K.toSubgroup
    ∃ hV : FiniteDimensional ℂ V,
    letI := hV
    ∀ φ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom φ = (f : _ → ℂ) →
    let Y : Submodule ℝ (StrongDual ℝ a) := (M.centralDirections hZM).comap L.toLinearMap
    let O := {x : StrongDual ℝ a | ∀ S ∈ parabolics R a, L x ∈ (D S).regular}
    let I := fun x => (project V).comp ((A.integrate vol φ (L x)).comp (project V))
    let W := fun x => weight R a (traced a N I x)
    let m := fun S (p : StrongDual ℝ a) => (D S).weight (L p)
    let U := fun (x : StrongDual ℝ a) S (d : StrongDual ℝ a) =>
      ((D S).rawInv (L x)).comp ((D S).raw (L (x + d)))
    let B := fun (x : StrongDual ℝ a) S d => operatorTrace ((U x S d).comp (I x))
    Dense O ∧ IsOpen O ∧ AnalyticOnNhd ℝ W Set.univ ∧
    (∀ x ∈ O, HasWeight R a (galleryHalfShift a m x (B x)) (W x)) ∧
    (∀ w, Continuous w → (∀ x ∈ O, HasWeight R a (galleryHalfShift a m x (B x)) (w x)) → w = W) ∧
    ∀ ψ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom ψ = (f : _ → ℂ) →
    let T := fun x => A.integrate vol ψ (L x)
    let w := fun x : Y => weight R a (traced a N T x.val)
    AnalyticOnParameterSubspace (X := StrongDual ℝ a) Y w ∧ ∀ x : Y,
    let C := fun S d => (shift a N x.val S d).comp (project V)
    let Q := limitOp R a C
    w x = W x.val ∧ Tendsto (weightedSum R a C) (𝓝[regular R a] 0) (𝓝 Q) ∧
    IsTraceClass (T x.val) ∧ IsTraceClass (Q.comp (T x.val)) ∧
    operatorTrace (Q.comp (T x.val)) = w x ∧
    (a = centralSpace R → w x = operatorTrace (T x.val))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
