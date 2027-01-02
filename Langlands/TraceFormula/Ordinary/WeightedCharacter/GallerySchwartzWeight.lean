import Langlands.TraceFormula.Ordinary.WeightedCharacter.GallerySchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.SchwartzWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GallerySmooth

/-! # Weighted characters of central Schwartz tests in a gallery -/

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

/-- At a central-character parameter the weighted trace is continuous on
central Schwartz tests. With the integrated test fixed, the weight is
obtained by analytic continuation of the raw half shift. -/
def GallerySchwartzWeightStatement : Prop :=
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
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i), SubgroupFunctor.range i ≤ Dynamic.centralizer χ →
    ∀ (ν : cocharacterLattice S), IsGenericCocharacter i ν →
    ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
      (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K →
    ∀ (Z : Subgroup (rationalPoints G)) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z),
    Z ≤ Subgroup.center (rationalPoints G) → IsClosed (Z : Set (rationalPoints G)) →
    ∀ hZM : Z ≤ levi χ, M.CentralAtBase hZM ζ.toMonoidHom →
    ∀ (n : ℕ) [Nonempty (Fin n)] (r : MatrixRepresentation G (Fin n)), IsClosedSubgroup r →
    ∀ (vol : Measure (rationalPoints G)) [IsHaarMeasure vol] [IsMulRightInvariant vol]
      (volZ : Measure Z) [IsHaarMeasure volZ] [volZ.Regular] [IsMulRightInvariant volZ]
      [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
      (volQ : Measure (LeftQuotient Z)), IsCompatible Z vol volZ volQ →
    ∀ x : StrongDual ℝ a, L x ∈ M.centralDirections hZM →
    let H := Completion (M.model (J P))
    let σ := centralInfHeight Z (rationalHeight (F := F) r)
    let C := CentralSchwartz (rationalXi hK hPK) σ Z ζ.toMonoidHom
    let O := {y : StrongDual ℝ a | ∀ S ∈ parabolics R a, L y ∈ (D S).regular}
    let m := fun S (p : StrongDual ℝ a) => (D S).weight (L p)
    let U := fun (y : StrongDual ℝ a) S (d : StrongDual ℝ a) =>
      ((D S).rawInv (L y)).comp ((D S).raw (L (y + d)))
    ∃ (I W : C →L[ℂ] (H →L[ℂ] H)) (Θ : C →L[ℂ] ℂ),
      RealizesLifts (A.induced (L x)).1 (A.continuous (L x)) vol volZ I ∧
      (∀ I' : C →L[ℂ] (H →L[ℂ] H),
        RealizesLifts (A.induced (L x)).1 (A.continuous (L x)) vol volZ I' → I' = I) ∧
      ∀ f : C,
      let B := fun (y : StrongDual ℝ a) S d => operatorTrace ((U y S d).comp (I f))
      let w := fun y => weight R a (traced a N (fun _ => I f) y)
      IsTraceClass (I f) ∧ IsTraceClass (W f) ∧
      Tendsto (weightedSum R a (fun S d => (shift a N x S d).comp (I f)))
        (𝓝[regular R a] 0) (𝓝 (W f)) ∧
      Θ f = operatorTrace (W f) ∧ Θ f = w x ∧
      (∀ φ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom φ = (f : _ → ℂ) →
        Θ f = weight R a (traced a N (fun y => A.integrate vol φ (L y)) x)) ∧
      (a = centralSpace R → W f = I f) ∧
      Dense O ∧ IsOpen O ∧ AnalyticOnNhd ℝ w Set.univ ∧
      (∀ y ∈ O, HasWeight R a (galleryHalfShift a m y (B y)) (w y)) ∧
      (∀ w', Continuous w' → (∀ y ∈ O, HasWeight R a (galleryHalfShift a m y (B y)) (w' y)) → w' = w) ∧
      ∀ K' : CompactOpenSubgroup (rationalPoints G),
      ∀ v u : fixedVectors (A.ρ (L x)) K'.toSubgroup,
        let b := fun q : LeftQuotient Z => f q.out * ⟪(v : H), A.ρ (L x) q.out (u : H)⟫_ℂ
        Integrable b volQ ∧ ⟪(v : H), I f (u : H)⟫_ℂ = ∫ q, b q ∂volQ

end Langlands.TraceFormula.Ordinary.WeightedCharacter
