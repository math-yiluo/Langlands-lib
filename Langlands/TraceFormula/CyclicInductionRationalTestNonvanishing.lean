import Langlands.TraceFormula.CyclicInductionFactoredOrbitalNonvanishing
import Langlands.TraceFormula.CyclicInductionFiniteTestCompletion
import Langlands.TraceFormula.GeneralLinearBaseChangeHaarData
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof
import Langlands.TraceFormula.CyclicInductionFullMatching

/-! # The nonzero geometric term of an upper rational selecting test -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4600

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ} (b : Module.Basis (Fin d) K L)

set_option hygiene false in local notation "GLₘ" => cyclicBaseGroup L m
set_option hygiene false in local notation "Wₘ" => weilGroup K L (cyclicBaseGroup K m)
set_option hygiene false in local notation "A" => AdelicGroupPoints L GLₘ
set_option hygiene false in local notation "AW" => AdelicGroupPoints K Wₘ
set_option hygiene false in local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in local notation "R" => rationalNormOneSubgroup L GLₘ
set_option hygiene false in local notation "P" => weilAdelicComparison K L m
set_option hygiene false in local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m
set_option hygiene false in local notation "U" => localIntegralFamily K L m
set_option hygiene false in local notation "M[" v "]" => GeneralLinear m (LocalBaseChangeAlgebra K L v)
set_option hygiene false in local notation "C[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

variable (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ GLₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure H).IsMulRightInvariant]

set_option hygiene false in local notation "α" => normalizedPositiveHaarMeasure L GLₘ TH iH hiH IH eH hcH
set_option hygiene false in local notation "rationalWeil[" x "]" => (P).symm ((E).symm (AdelicGL.rational L m x))

set_option maxHeartbeats 4500000 in
/-- The nonzero local orbital integrals of the selecting tensor and
positivity of its infinite factors give a nonzero rational geometric
term in the ordinary simple trace expansion. -/
def CyclicInductionRationalTestNonvanishingStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {m d : ℕ} (b : Module.Basis (Fin d) K L)
    (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ GLₘ)
    (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
    (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
    (hcH : IsCentral iH) [(Measure.haar : Measure H).IsMulRightInvariant] : Prop :=
  ∀ (S : Finset (Place K)), (∀ v : InfinitePlace K, (Sum.inl v : Place K) ∈ S) →
  ∀ (μloc : ∀ i : Place K, Measure M[i]), (∀ i ∈ S, (μloc i).IsHaarMeasure) →
  ∀ (x : GeneralLinear m L) (w : FinitePlace L),
    IsRegularSemisimple (restrictionEmbedding b m x) →
    IsRegularElliptic (FiniteAdelicGL.localProjection L m w (AdelicGL.finite L m (AdelicGL.rational L m x))) →
    (∀ i ∉ S, atPlace K Wₘ i rationalWeil[x] ∈ U i ∧ IsTwistedCosetCondition (MonoidHom.id _)
      (atPlace K Wₘ i rationalWeil[x]) (U i : Set _)) →
  ∀ (f : C_c(A, ℂ)) (loc : ∀ i : Place K, M[i] → ℂ),
    IsAdelicFactorization K S (fun v z => loc v (localPointsEquiv K L m v z)) U (f ∘ P) →
    (∀ i ∈ S, Continuous (loc i)) → (∀ i ∈ S, HasCompactSupport (loc i)) →
    let arch (y : AW) := ∏ v : InfinitePlace K,
      loc (.inl v) (localPointsEquiv K L m (.inl v) (atPlace K Wₘ (.inl v) y))
    (∀ y, 0 ≤ (arch y).re) → 0 < (arch rationalWeil[x]).re →
    (∀ p : FinitePlace K, (.inr p : Place K) ∈ S →
      HasNonzeroRationalTensorOrbitalIntegral p x (μloc (.inr p)) (loc (.inr p))) →
    ∃ (r : R) (D : TwistedGeometricMeasures R (MonoidHom.id H) r.val Measure.haar),
      D.term (fun y => ∫ a, f (positivePointMap L GLₘ TH iH a * y.val) ∂α) ≠ 0

set_option maxHeartbeats 10500000 in
set_option synthInstance.maxHeartbeats 450000 in
theorem cyclicInductionRationalTestNonvanishing :
    CyclicInductionRationalTestNonvanishingStatement b TH iH hiH IH eH hcH := by
  intro S hS μloc hμ x w hx hEll hTail f loc hFact hCont hSupp arch hPos hPosx hLocal
  obtain ⟨r, hr⟩ := exists_rationalNormOne_gl (K := L) (n := m) x
  let rW := (P).symm r.val.val
  have hrW : rW = rationalWeil[x] := congrArg (P).symm ((E).injective (hr.trans ((E).apply_symm_apply _).symm))
  have hLoc (i : Place K) :
      localPointsHomeomorph K L m i (atPlace K Wₘ i rW) = localRational K L m i x :=
    weilLocalComponent_of_rational K L m r.val.val x hr i
  have hEll' : IsRegularElliptic (FiniteAdelicGL.localProjection L m w (AdelicGL.finite L m (E r.val.val))) :=
    hr.symm ▸ hEll
  have hRegular := isRegularSemisimple_of_localProjection_rational L m w x hEll
  have hClosed := isClosed_gl_normOneOrbit L m TH iH hiH IH eH hcH r.val hr hRegular
  obtain ⟨D⟩ := nonempty_geometricMeasures_of_isRegularSemisimple (K := L) (n := m) r.val hr hRegular
  let M := weilHaarFactors K L m S hS generalLinearIntegralFamilyTopology μloc hμ
  let localTest (i : Place K) := loc i ∘ localPointsHomeomorph K L m i
  have hOrb (p : FinitePlace K) (hp : (.inr p : Place K) ∈ S) :
      ∀ (μT : Measure (C[atPlace K Wₘ (.inr p) rW])) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (ν : Measure (LeftQuotient (C[atPlace K Wₘ (.inr p) rW]))),
      IsCompatible (C[atPlace K Wₘ (.inr p) rW]) (M.localMeasure (.inr p)) μT ν →
        orbitalIntegral (atPlace K Wₘ (.inr p) rW) ν (localTest (.inr p)) ≠ 0 := by
    intro μT _ _ ν hν
    let δ := atPlace K Wₘ (.inr p) rW
    let c := localPointsHomeomorph K L m (.inr p)
    let e := WeightedOrbitalEquiv.centralizerEquiv c δ
    let ν' := ν.map (WeightedOrbitalEquiv.quotientEquiv c δ)
    let μT' := μT.map e
    let : μT'.IsHaarMeasure := e.isHaarMeasure_map μT
    let : μT'.IsMulRightInvariant := isMulRightInvariant_map e μT
    have hν' := WeightedOrbitalEquiv.isCompatible_map c δ (M.localMeasure (.inr p)) μT ν hν
    have hM : (M.localMeasure (.inr p)).map c = μloc (.inr p) :=
      weilHaarFactors_coordinateMeasure_of_mem K L m S hS generalLinearIntegralFamilyTopology μloc hμ hp
    let NonzeroAt (z : M[.inr p]) : Prop :=
      ∀ (mT : Measure (C[z])) [mT.IsHaarMeasure] [mT.IsMulRightInvariant]
        (νT : Measure (LeftQuotient (C[z]))), IsCompatible (C[z]) (μloc (.inr p)) mT νT →
        orbitalIntegral z νT (loc (.inr p)) ≠ 0
    have hNZ : NonzeroAt (c δ) := (hLoc (.inr p)).symm ▸ hLocal p hp
    exact (orbitalIntegral_map_quotientEquiv c δ ν (loc (.inr p))) ▸ hNZ μT' ν' (hM ▸ hν')
  have hTail' (i : Place K) (hi : i ∉ S) : atPlace K Wₘ i rW ∈ U i ∧
      IsTwistedCosetCondition (MonoidHom.id _) (atPlace K Wₘ i rW) (U i : Set _) := by
    rw [hrW]
    exact hTail i hi
  have hPos' : 0 < (arch rW).re := by
    rw [hrW]
    exact hPosx
  refine ⟨r, D, ?_⟩
  refine cyclicInductionFactoredOrbitalNonvanishing M TH iH hiH IH eH hcH w r hEll' hClosed
    (placeCentralizer_mul_comm_weil b x hx rW hLoc) hS hTail' f localTest hFact
    (fun i hi => (hCont i hi).comp (localPointsHomeomorph K L m i).continuous)
    (fun i hi => (hSupp i hi).comp_homeomorph (localPointsHomeomorph K L m i).toHomeomorph)
    hPos hPos' hOrb D

end Langlands.TraceFormula
