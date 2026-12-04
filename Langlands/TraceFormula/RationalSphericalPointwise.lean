import Langlands.TraceFormula.RationalSphericalTraceComparison
import Langlands.TraceFormula.RationalFiniteMatchingFamily
import Langlands.TraceFormula.RationalCutoffTestSelection
import Langlands.TraceFormula.DistinguishedLocalCalibration
import Langlands.TraceFormula.BaseChangeFiniteTensorLevels
import Langlands.TraceFormula.CyclicComparisonMeasureSetup
import Langlands.TraceFormula.SplitAdelicInfiniteFactors
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport
import Langlands.TraceFormula.BaseChangeSmoothingTensorFactors
import Langlands.TraceFormula.RationalNormPairCentralizers
import Langlands.TraceFormula.RationalCalibrationTransport
import Langlands.TraceFormula.OrdinaryTensorCalibrationTrace
import Langlands.TraceFormula.UniformConcordantSmoothingMoments
import Langlands.TraceFormula.CuspidalSphericalTraceComparison
import Langlands.TraceFormula.CalibratedSingleOrbitSmoothingTrace
import Langlands.TraceFormula.AdelicPeriodicSmoothingLevel
import Langlands.TraceFormula.FixedLevelCuspidalTraceClass
import Langlands.TraceFormula.WeilCuspidalSpectralTransport
import Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationProof
import Langlands.TraceFormula.GeneralLinearBaseChangeTraceComparisonProof
import Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.BaseChange.FundamentalLemmaFromRationalConcordance
import Langlands.BaseChange.BaseChangeTestLevel
import Langlands.BaseChange.RegularElementaryConcordance
import Langlands.BaseChange.StrictWeightCharacters

/-! # The spherical fundamental lemma from the global trace inputs -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NumberField ComplexOrder Langlands.TraceFormula.PlaceCompletion Matrix.Norms.Operator

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands Langlands.Hecke.TestFunction Langlands.Unramified
open Langlands.QuotientIntegration Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Hecke Langlands.Analysis.OperatorIdeals
open AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance (K : Type) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance {S : Type} [CommRing S] [TopologicalSpace S] (n : ℕ) :
    MeasurableSpace (Langlands.GeneralLinear n S) := borel _
private local instance {S : Type} [CommRing S] [TopologicalSpace S] (n : ℕ) :
    BorelSpace (Langlands.GeneralLinear n S) := ⟨rfl⟩
private local instance (K : Type) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _
private local instance (K : Type) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

section DistinguishedTests

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (degree r : ℕ) (hCyc : IsCyclicAlgebra σ degree)
  (hUnram : E.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex)
  (b : SphericalHeckeAlgebra E r →ₐ[ℂ] SphericalHeckeAlgebra F r)

/-- Include the calibration test with the elementary and spherical families
at the distinguished place. -/
abbrev DistinguishedTraceTestIndex := Option (StrictWeight (r + 1) ⊕ SphericalHeckeAlgebra E r)

private def lowerTraceTest (calibration : SchwartzBruhat (Langlands.GeneralLinear (r + 1) F.Carrier)) :
    DistinguishedTraceTestIndex E r → SchwartzBruhat (Langlands.GeneralLinear (r + 1) F.Carrier)
  | none => calibration
  | some j => Sum.elim
      (fun w : StrictWeight (r + 1) => (regularElementaryBaseChangeTests F E σ degree hCyc hUnram w.val w.property).2)
      (fun f : SphericalHeckeAlgebra E r => (b f).val) j

private def upperTraceTest (calibration : SchwartzBruhat (Langlands.GeneralLinear (r + 1) E.Carrier)) :
    DistinguishedTraceTestIndex E r → SchwartzBruhat (Langlands.GeneralLinear (r + 1) E.Carrier)
  | none => calibration
  | some j => Sum.elim
      (fun w : StrictWeight (r + 1) => (regularElementaryBaseChangeTests F E σ degree hCyc hUnram w.val w.property).1)
      (fun f : SphericalHeckeAlgebra E r => f.val) j

private theorem exists_levels_fix_traceTests
    (calF : SchwartzBruhat (Langlands.GeneralLinear (r + 1) F.Carrier))
    (calE : SchwartzBruhat (Langlands.GeneralLinear (r + 1) E.Carrier)) :
    ∃ (JF : OpenSubgroup (Langlands.GeneralLinear (r + 1) F.Carrier))
      (JE : OpenSubgroup (Langlands.GeneralLinear (r + 1) E.Carrier)),
      IsCompact (JF : Set (Langlands.GeneralLinear (r + 1) F.Carrier)) ∧
      IsCompact (JE : Set (Langlands.GeneralLinear (r + 1) E.Carrier)) ∧
      ∀ j : DistinguishedTraceTestIndex E r,
        lowerTraceTest F E σ degree r hCyc hUnram b calF j ∈ biInvariant JF.toSubgroup JF.toSubgroup ∧
        upperTraceTest F E σ degree r hCyc hUnram calE j ∈ biInvariant JE.toSubgroup JE.toSubgroup := by
  obtain ⟨JF, JE, hJF, hJE, hF, hE, hSphF, hSphE, hElem⟩ :=
    baseChangeTestLevel p F E σ degree r hCyc hUnram calF calE
  refine ⟨JF, JE, hJF, hJE, ?_⟩
  rintro (_ | weight | f)
  · exact ⟨hF, hE⟩
  · exact ⟨(hElem weight.val weight.property).2, (hElem weight.val weight.property).1⟩
  · exact ⟨hSphF (b f), hSphE f⟩

end DistinguishedTests

section Coefficients

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

local notation "A" => fun v : FinitePlace K => FiniteCompletion K v
local notation "B" => fun v : FinitePlace K => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "GLA" => fun v : FinitePlace K => Langlands.GeneralLinear (r + 1) (A v)
local notation "GLB" => fun v : FinitePlace K => Langlands.GeneralLinear (r + 1) (B v)
local notation "G" => cyclicBaseGroup K (r + 1)
local notation "W" => cyclicWeilGroup K L (r + 1)

private local instance (v : FinitePlace K) : Algebra (A v) (B v) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : DecidableEq (FinitePlace K) := Classical.decEq _

omit [NumberField L] in
/-- Update the ordinary and upper finite test and measure families at the
cutoff place. At all other places keep the original concordant pair. -/
private theorem concordantFiniteFamily_update
    (σ : L ≃ₐ[K] L) (degree : ℕ)
    (baseMeasure : ∀ v, Measure (GLA v)) (upperMeasure : ∀ v, Measure (GLB v))
    (baseTest : ∀ v, SchwartzBruhat (GLA v)) (upperTest : ∀ v, SchwartzBruhat (GLB v))
    (hHaar : ∀ v, (baseMeasure v).IsHaarMeasure ∧ (upperMeasure v).IsHaarMeasure)
    (hMatch : ∀ v, AreConcordant (F := A v) (localGalois K L σ (.inr v)) degree
      (baseMeasure v) (upperMeasure v) (upperTest v) (baseTest v))
    (place : FinitePlace K) (mF : Measure (GLA place)) (mE : Measure (GLB place))
    (f : SchwartzBruhat (GLA place)) (φ : SchwartzBruhat (GLB place))
    (hF : mF.IsHaarMeasure) (hE : mE.IsHaarMeasure)
    (hAt : AreConcordant (F := A place) (localGalois K L σ (.inr place)) degree mF mE φ f) :
    let μF := Function.update baseMeasure place mF
    let μE := Function.update upperMeasure place mE
    let fF := Function.update baseTest place f
    let fE := Function.update upperTest place φ
    (∀ v, (μF v).IsHaarMeasure ∧ (μE v).IsHaarMeasure) ∧
    (∀ v, AreConcordant (F := A v) (localGalois K L σ (.inr v)) degree
      (μF v) (μE v) (fE v) (fF v)) := by
  intro μF μE fF fE
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v = place
    · subst v
      simpa only [μF, μE, Function.update_self] using And.intro hF hE
    · simpa only [μF, μE, Function.update_of_ne hv] using hHaar v
  · intro v
    by_cases hv : v = place
    · subst v
      simpa only [μF, μE, fF, fE, Function.update_self] using hAt
    · simpa only [μF, μE, fF, fE, Function.update_of_ne hv] using hMatch v

omit [NumberField L] in
/-- Construct the distinguished calibration within an otherwise fixed
finite family and obtain matching for the calibration and for every strict
weight, with the same ambient measures throughout. -/
private theorem distinguishedConcordantFiniteFamilies
    (σK : L ≃ₐ[K] L) (v₀ : FinitePlace K)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (degree : ℕ) (hCyc : IsCyclicAlgebra σ degree)
    (hUnram : E.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex)
    (b : SphericalHeckeAlgebra E r →ₐ[ℂ] SphericalHeckeAlgebra F r)
    (eF : A v₀ ≃+* F.Carrier) (eE : B v₀ ≃+* E.Carrier)
    (hF : Continuous eF) (hF' : Continuous eF.symm) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hScalar : ∀ x : A v₀, eE (algebraMap (A v₀) (B v₀) x) = algebraMap F.Carrier E.Carrier (eF x))
    (hTwist : ∀ x : B v₀, eE (localGalois K L σK (.inr v₀) x) = σ (eE x))
    (delta : GLB v₀) (gamma : GLA v₀)
    (hAssoc : IsNormAssociated (localGalois K L σK (.inr v₀)) degree delta gamma)
    (hEll : IsRegularElliptic gamma)
    (baseMeasure : ∀ v, Measure (GLA v)) (upperMeasure : ∀ v, Measure (GLB v))
    (baseTest : ∀ v, SchwartzBruhat (GLA v)) (upperTest : ∀ v, SchwartzBruhat (GLB v))
    (hHaar : ∀ v, (baseMeasure v).IsHaarMeasure ∧ (upperMeasure v).IsHaarMeasure)
    (hMatch : ∀ v, AreConcordant (F := A v) (localGalois K L σK (.inr v)) degree
      (baseMeasure v) (upperMeasure v) (upperTest v) (baseTest v)) :
    let κF := generalLinearRingEquiv (n := r + 1) eF hF hF'
    let κE := generalLinearRingEquiv (n := r + 1) eE hE hE'
    let μF := Function.update baseMeasure v₀ ((sphericalHaar F r).map κF.symm)
    let μE := Function.update upperMeasure v₀ ((sphericalHaar E r).map κE.symm)
    ∃ (calF : SchwartzBruhat (Langlands.GeneralLinear (r + 1) F.Carrier))
      (calE : SchwartzBruhat (Langlands.GeneralLinear (r + 1) E.Carrier)),
      let testsF (j : DistinguishedTraceTestIndex E r) :=
        Function.update baseTest v₀ (pullback κF.toHomeomorph (lowerTraceTest F E σ degree r hCyc hUnram b calF j))
      let testsE (j : DistinguishedTraceTestIndex E r) :=
        Function.update upperTest v₀ (pullback κE.toHomeomorph (upperTraceTest F E σ degree r hCyc hUnram calE j))
      (∀ v, (μF v).IsHaarMeasure ∧ (μE v).IsHaarMeasure) ∧
      ConcordAt σ degree (sphericalHaar F r) (sphericalHaar E r) calE calF (κE delta) (κF gamma) ∧
      (∀ x, 0 ≤ calF x) ∧ calF (κF gamma) = 1 ∧
      (∀ v, AreConcordant (F := A v) (localGalois K L σK (.inr v)) degree
        (μF v) (μE v) (testsE none v) (testsF none v)) ∧
      ∀ (weight : StrictWeight (r + 1)) v,
        AreConcordant (F := A v) (localGalois K L σK (.inr v)) degree
          (μF v) (μE v) (testsE (some (.inl weight)) v) (testsF (some (.inl weight)) v) := by
  intro κF κE μF μE
  obtain ⟨hμF, hμE, hPull, hCalibration⟩ := distinguishedLocalCalibration K L v₀ σK p F E σ
    degree r hCyc eF eE hF hF' hE hE' hScalar hTwist
  obtain ⟨calE, calF, hCal, hAt, hValue, hNN⟩ := hCalibration delta gamma hAssoc hEll
  have hCalPull := hPull calE calF hCal
  obtain ⟨hHaar', hMatch'⟩ := concordantFiniteFamily_update K L r σK degree
    baseMeasure upperMeasure baseTest upperTest hHaar hMatch v₀ _ _
    (pullback κF.toHomeomorph calF) (pullback κE.toHomeomorph calE) hμF hμE hCalPull
  refine ⟨calF, calE, hHaar', hAt, hNN, hValue, hMatch', ?_⟩
  intro weight
  let pair := regularElementaryBaseChangeTests F E σ degree hCyc hUnram weight.val weight.property
  have hElementary : AreConcordant σ degree (sphericalHaar F r) (sphericalHaar E r) pair.1 pair.2 :=
    regularElementaryConcordance F E σ hCyc hUnram weight.val weight.property
  exact (concordantFiniteFamily_update K L r σK degree baseMeasure upperMeasure baseTest upperTest
    hHaar hMatch v₀ _ _ (pullback κF.toHomeomorph pair.2) (pullback κE.toHomeomorph pair.1)
    hμF hμE (hPull pair.1 pair.2 hElementary)).2

end Coefficients

section CuspidalPlace

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable (K : Type) [Field K] [NumberField K] (n : ℕ) (place : FinitePlace K)

local notation "G" => cyclicBaseGroup K n
local notation "A" => FiniteCompletion K place
local notation "M" => PlaceGroupPoints K G (Sum.inr place)
local notation "H" => Langlands.GeneralLinear n A

private def nonzeroOrdinaryOrbitalIntegral (f : H → ℂ) (element : H) : Prop :=
  ∀ (ambient : Measure H) [ambient.IsHaarMeasure]
    (centralizer : Measure (glCentralizer element)) [centralizer.IsHaarMeasure] [centralizer.IsMulRightInvariant]
    (quotient : Measure (LeftQuotient (glCentralizer element))),
  IsCompatible (glCentralizer element) ambient centralizer quotient → orbitalIntegral element quotient f ≠ 0

/-- A nonzero orbital integral of the cuspidal matrix factor gives the
local nonvanishing input at the actual rational norm-one point. -/
private theorem rationalCuspFactor_nonvanishing [MeasurableSpace M] [BorelSpace M]
    (gamma : Langlands.GeneralLinear n K) (f : H → ℂ)
    (hReg : IsRegularSemisimple (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma))
    (hOrbital : nonzeroOrdinaryOrbitalIntegral K n place f
      (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma)) :
    let point := rationalNormOne K G ((GeneralLinearGroupPoints.rationalEquiv K n).symm gamma)
    let localPoint := normOneFinitePlaceProjection K G place point
    LocalOrbitalNonvanishingAt K G place localPoint (f ∘ localMatrixHomeomorph K n place) := by
  intro point localPoint
  have hValue :
      localMatrixHomeomorph K n place localPoint = Matrix.GeneralLinearGroup.map (algebraMap K A) gamma := by
    change localGLEquiv K n (.inr place) (atPlace K G (.inr place)
      (rational K G ((GeneralLinearGroupPoints.rationalEquiv K n).symm gamma))) = _
    rw [localGLEquiv_atPlace_rational, MulEquiv.apply_symm_apply]
    rfl
  have hOrbital' : nonzeroOrdinaryOrbitalIntegral K n place f (localMatrixHomeomorph K n place localPoint) :=
    hValue.symm ▸ hOrbital
  exact localOrbitalNonvanishingAt_of_matrix K n place f localPoint (hValue.symm ▸ hReg) hOrbital'

end CuspidalPlace

section InfinitePlaces

variable (K : Type) [Field K] [NumberField K] (n : ℕ)
  (w : InfinitePlace K)

local notation "H" => Langlands.GeneralLinear n w.Completion

omit [NumberField K] in
private theorem infiniteMatrix_locallyCompactSpace : LocallyCompactSpace H := by
  let : RCLike w.Completion := InfinitePlaceGroupPoints.completionRCLike K w
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
  exact (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) w.Completion)).locallyCompactSpace

omit [NumberField K] in
private theorem infiniteMatrix_secondCountableTopology : SecondCountableTopology H := by
  let : RCLike w.Completion := InfinitePlaceGroupPoints.completionRCLike K w
  let : SecondCountableTopology w.Completion := infiniteCompletion_secondCountableTopology K w
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → w.Completion))
  exact (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) w.Completion)).isInducing.secondCountableTopology

private noncomputable def infiniteMatrixHaar : Measure H := by
  let : LocallyCompactSpace H := infiniteMatrix_locallyCompactSpace K n w
  exact Measure.haar

omit [NumberField K] in
private theorem infiniteMatrixHaar_isHaar : (infiniteMatrixHaar K n w).IsHaarMeasure := by
  let : LocallyCompactSpace H := infiniteMatrix_locallyCompactSpace K n w
  exact inferInstanceAs ((Measure.haar : Measure H).IsHaarMeasure)

private theorem infiniteUpperMatrix_topology (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] (σK : L ≃ₐ[K] L) (m : ℕ)
    (hSplit : IsCyclicShiftSplit K L w.Completion σK (m + 1)) :
    LocallyCompactSpace (Langlands.GeneralLinear n (LocalBaseChangeAlgebra K L (.inl w))) ∧
      SecondCountableTopology (Langlands.GeneralLinear n (LocalBaseChangeAlgebra K L (.inl w))) := by
  let : LocallyCompactSpace (Langlands.GeneralLinear n (placeCompletion K (.inl w))) :=
    infiniteMatrix_locallyCompactSpace K n w
  let : SecondCountableTopology (Langlands.GeneralLinear n (placeCompletion K (.inl w))) :=
    infiniteMatrix_secondCountableTopology K n w
  obtain ⟨split, _⟩ := hSplit
  let coords := (infiniteSplitMatrixCoordinates K L w n m split).toHomeomorph
  exact ⟨coords.isOpenEmbedding.locallyCompactSpace, coords.secondCountableTopology⟩

end InfinitePlaces

section SphericalComparison

private theorem sphericalWeilAffine {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :
    IsAffine (cyclicWeilGroup K L n).X.left := inferInstance

private theorem sphericalWeilFiniteType {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :
    LocallyOfFiniteType (cyclicWeilGroup K L n).X.hom := inferInstance

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

attribute [local instance] sphericalWeilAffine sphericalWeilFiniteType

private theorem weilCuspidalMultiplicityOne
    (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{0})
    (hW : IsConnectedReductive (cyclicWeilGroup K L (r + 1)))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ cyclicWeilGroup K L (r + 1))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (iso : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (cyclicWeilGroup K L (r + 1)))).IsMulRightInvariant] :
    let W := cyclicWeilGroup K L (r + 1)
    let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I iso hc
    let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I iso hc
    ∀ P Q : Submodule ℂ S, Langlands.Analysis.IsIrreducibleClosedSummand π P →
      Langlands.Analysis.IsIrreducibleClosedSummand π Q →
      ∀ (hPi : ∀ a x, x ∈ P → π a x ∈ P) (V : P ≃ₗᵢ[ℂ] Q),
        (∀ a (x : P), (V ⟨π a x, hPi a x x.2⟩ : S) = π a (V x)) → P = Q := by
  intro W S π P Q hP hQ hPi V hV
  have hOne := (weilCuspidalSpectralTransport K L r hPD hW T i hi I iso hc).2 P Q
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact hOne hP hQ hPi V hV

end SphericalComparison

private theorem weilCuspidalMultiplicityForSphericalComparison
    (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ)
    (hPD : ParabolicDynamicStatement.{0})
    (hW : IsConnectedReductive (cyclicWeilGroup K L (r + 1)))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ cyclicWeilGroup K L (r + 1))
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (iso : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (cyclicWeilGroup K L (r + 1)))).IsMulRightInvariant] :
    let W := cyclicWeilGroup K L (r + 1)
    let S := fullAEL2CuspidalSubmodule K W hPD hW T i hi I iso hc
    let π := fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I iso hc
    ∀ P Q : Submodule ℂ S, Langlands.Analysis.IsIrreducibleClosedSummand π P →
      Langlands.Analysis.IsIrreducibleClosedSummand π Q →
      ∀ (hPi : ∀ a x, x ∈ P → π a x ∈ P) (V : P ≃ₗᵢ[ℂ] Q),
        (∀ a (x : P), (V ⟨π a x, hPi a x x.2⟩ : S) = π a (V x)) → P = Q :=
  weilCuspidalMultiplicityOne K L r hPD hW T i hi I iso hc

section SphericalAssembly

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

attribute [local instance] sphericalWeilAffine sphericalWeilFiniteType

/-- Run tactics with unification restricted to reducible definitions and
instances, with transparency respected in instance arguments. -/
local macro "reducibly " t:tacticSeq : tactic =>
  `(tactic| set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
        with_reducible_and_instances $t)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem rationalPointwise_of_globalTraceInputs
    (hGlobal : GeneralLinearBaseChangeGlobalMatchingStatement.{0})
    (hLocalG : GeneralLinearCuspidalLocalComponentTraceStatement.{0, 0})
    (hLocalW : WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{0, 0}) :
    RationalSphericalConcordanceAtAuxiliaryPairStatement.{u, v} := by
  classical
  intro p hp F E hAlgebra hScalarTower σ m r hCyclic hUnram b hb spherical K L fK fL nK nL hKL hDim σK hCyclicK hArch hInert
    v₀ vCusp vEll hCusp₀ hEll₀ hEllCusp hSplitCusp hSplitEll
    eF eE heF heF' heE heE' hScalar hTwist Gc Ec ρF _ ρE _ ψ cuspF cuspE hMatchCusp hψ hCusp
    delta gamma hAssoc hReg hEll₀γ hEllCuspγ hEllCutγ hCuspValue hCuspOrbital
  let n := r + 1
  let G := cyclicBaseGroup K n
  let W := cyclicWeilGroup K L n
  let T := Gm (Spec (CommRingCat.of K))
  let iG := GeneralLinear.scalarTorus (Fin n) (CommRingCat.of K)
  let iW := weilScalarTorus K L r
  let iso := splitTorus.gmIso (Spec (CommRingCat.of K))
  let τ := unitGaloisAut K L G σK
  let Θ := adelicAut K τ
  let hPD := parabolicDynamic.{0}
  obtain ⟨hG, hW, hcG, hcW, hiG, hiW, hIndexG, hIndexW, hUnit, hFix,
    hRightG, hRightW, hInvG, hInvW, hΘHaar, hΘ, hΘQ⟩ := cyclicComparisonMeasureSetup K L σK r
  let := hIndexG
  let := hIndexW
  let := hRightG
  let := hRightW
  let := hInvG
  let := hInvW
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let : CompactSpace (AdeleQuotient L) := compactSpace_adeleQuotient L
  let A (w : FinitePlace K) := FiniteCompletion K w
  let B (w : FinitePlace K) := LocalBaseChangeAlgebra K L (.inr w)
  let ALocal (i : Place K) := Langlands.GeneralLinear n (placeCompletion K i)
  let BLocal (i : Place K) := Langlands.GeneralLinear n (LocalBaseChangeAlgebra K L i)
  let : ∀ w : FinitePlace K, Algebra (A w) (B w) :=
    fun w => LocalBaseChangeAlgebra.algebra K L (.inr w)
  let gammaAt (w : FinitePlace K) : Langlands.GeneralLinear n (A w) :=
    Matrix.GeneralLinearGroup.map (algebraMap K (A w)) gamma
  let deltaAt (w : FinitePlace K) : Langlands.GeneralLinear n (B w) :=
    Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr w)).toRingHom delta
  let qG := (GeneralLinearGroupPoints.rationalEquiv K n).symm gamma
  let qW := (rationalWeilGLEquiv K L n).symm delta
  let rG : rationalNormOneSubgroup K G := ⟨rationalNormOne K G qG, ⟨qG, rfl⟩⟩
  let rW : rationalNormOneSubgroup K W := ⟨rationalNormOne K W qW, ⟨qW, rfl⟩⟩
  have hPair := rationalNormPairCentralizers K L n
  unfold RationalNormPairCentralizersStatement at hPair
  reducibly have hPairAt := hPair σK (m + 1) hCyclicK delta gamma hAssoc hReg v₀ hEll₀γ
  obtain ⟨hCoordW, hCoordG, _, hCommG, hCommW⟩ := hPairAt
  let target (w : InfinitePlace K) : Langlands.GeneralLinear n w.Completion :=
    Matrix.GeneralLinearGroup.map (algebraMap K w.Completion) gamma
  let archMeasureF (w : InfinitePlace K) := infiniteMatrixHaar K n w
  let : ∀ w, (archMeasureF w).IsHaarMeasure := infiniteMatrixHaar_isHaar K n
  obtain ⟨archMeasureE, archTestF, archTestE, hArchMeasureE, hmInfG, hmInfW, hLocalArch, hSmoothG, hSmoothW,
    haG, hsG, haW, hsW, hSymmG, hSymmW, hTwistInf, hPower⟩ :=
    splitAdelicInfiniteFactors K L σK n m hW hArch archMeasureF target
  let archCoordinatesG := archimedeanTensorCoordinates K G (fun w => localGLHomeomorph K n (.inl w))
  let archCoordinatesW := archimedeanTensorCoordinates K W (fun w => localPointsHomeomorph K L n (.inl w))
  let mInfG := Measure.map archCoordinatesG.symm (Measure.pi archMeasureF)
  let mInfW := Measure.map archCoordinatesW.symm (Measure.pi archMeasureE)
  let : mInfG.IsHaarMeasure := hmInfG
  let : mInfW.IsHaarMeasure := hmInfW
  let : ∀ w, (archMeasureE w).IsHaarMeasure := hArchMeasureE
  let aG : InfiniteAdelicGroupPoints K G → ℂ := fun x => ∏ w, archTestF w (archCoordinatesG x w)
  let aW : InfiniteAdelicGroupPoints K W → ℂ := fun x => ∏ w, archTestE w (archCoordinatesW x w)
  obtain ⟨mFinG, hFinG, _, hProdG⟩ := adelicComplementaryHaar K G hG mInfG
  obtain ⟨mFinW, hFinW, _, hProdW⟩ := adelicComplementaryHaar K W hW mInfW
  let := hFinG
  let := hFinW
  let qInfG := positiveConvolutionPower mInfG aG 1
  let qInfW := positiveConvolutionPower mInfW aW 1
  have hIG : IsCompact (tsupport qInfG) :=
    (positiveConvolutionPower_continuous_hasCompactSupport mInfG haG hsG 1).2
  have hIW : IsCompact (tsupport qInfW) :=
    (positiveConvolutionPower_continuous_hasCompactSupport mInfW haW hsW 1).2
  obtain ⟨s, hThree, hOutside, _⟩ :=
    rationalFinitePlaceTests K L σK (m + 1) r hCyclicK delta gamma hAssoc hReg {v₀, vCusp, vEll}
  have hv₀ : v₀ ∈ s := hThree (by simp)
  have hvCusp : vCusp ∈ s := hThree (by simp)
  have hvEll : vEll ∈ s := hThree (by simp)
  let distinguished : s := ⟨v₀, hv₀⟩
  let S : Finset (Place K) := Finset.univ.disjSum s
  have hInfS (w : InfinitePlace K) : (Sum.inl w : Place K) ∈ S :=
    Finset.inl_mem_disjSum.mpr (Finset.mem_univ w)
  obtain ⟨⟨hIntegralG, hTailG⟩, ⟨hIntegralW, hTailW⟩⟩ := baseChangeFiniteIntegralTopology K L n
  obtain ⟨splitCusp, hShiftCusp⟩ := hSplitCusp
  obtain ⟨splitEll, hShiftEll⟩ := hSplitEll
  obtain ⟨baseMeasure, upperMeasure, fixedF, fixedE, hBaseHaar, hBaseMatch, hBaseCusp,
    hUpperCusp, hFixedCusp, hFixedUpperCusp, hFixedPositive⟩ :=
    rationalFiniteMatchingFamily K L r σK m hCyclicK delta gamma hAssoc hReg vCusp
      splitCusp hShiftCusp ρF ρE ψ hMatchCusp
  let κF := generalLinearRingEquiv (n := n) eF heF heF'
  let κE := generalLinearRingEquiv (n := n) eE heE heE'
  have hAssoc₀ : IsNormAssociated (localGalois K L σK (.inr v₀)) (m + 1) (deltaAt v₀) (gammaAt v₀) :=
    localize_normAssociated K L σK (m + 1) n (.inr v₀) delta gamma hAssoc
  obtain ⟨calF, calE, hHaar₀, hCalAt, hCalSign, hCalValue, hCalMatch₀, hElementaryMatch₀⟩ :=
    distinguishedConcordantFiniteFamilies K L r σK v₀ F E σ (m + 1) hCyclic hUnram b
      eF eE heF heF' heE heE' hScalar hTwist (deltaAt v₀) (gammaAt v₀) hAssoc₀ hEll₀γ
      baseMeasure upperMeasure fixedF fixedE hBaseHaar hBaseMatch
  let idx := DistinguishedTraceTestIndex E r
  let testF := lowerTraceTest F E σ (m + 1) r hCyclic hUnram b calF
  let testE := upperTraceTest F E σ (m + 1) r hCyclic hUnram calE
  let two : Bool → idx
    | false => none
    | true => some (.inr spherical)
  let initialF (j : idx) := Function.update fixedF v₀ (pullback κF.toHomeomorph (testF j))
  let initialE (j : idx) := Function.update fixedE v₀ (pullback κE.toHomeomorph (testE j))
  let μF₀ := Function.update baseMeasure v₀ ((sphericalHaar F r).map κF.symm)
  let μE₀ := Function.update upperMeasure v₀ ((sphericalHaar E r).map κE.symm)
  let : ValuativeRel (A vEll) := (CompletionPadic.topologicalData vEll).valuativeRel
  let : IsNonarchimedeanLocalField (A vEll) := (CompletionPadic.topologicalData vEll).localField
  let cutMeasureF := μF₀ vEll
  let : cutMeasureF.IsHaarMeasure := (hHaar₀ vEll).1
  let splitMeasureE := splitProductMeasure (m := m + 1) cutMeasureF
  let : splitMeasureE.IsHaarMeasure := splitProductMeasure_isHaar cutMeasureF
  have hCut := rationalCutoffTestSelection K L m n vEll
  unfold RationalCutoffTestSelectionStatement at hCut
  reducibly have hCutσ := hCut generalLinearWeilAdelicTwist σK hCyclicK
  have hCutTwist := hCutσ splitEll hShiftEll
  reducibly
    have hCutGroups := hCutTwist T iG hiG hcG iW hiW PUnit iso s hvEll (hTailG s) (hTailW s)
      hIntegralG hIntegralW
  reducibly
    have hCutTests := hCutGroups (tsupport qInfG) (tsupport qInfW) hIG hIW
      (fun j => initialF (two j)) (fun j => initialE (two j)) delta gamma hAssoc hReg hEllCutγ
  reducibly
    have hCutAt := hCutTests cutMeasureF splitMeasureE
      (splitProductMeasure_isSplitProductHaar cutMeasureF)
  obtain ⟨conjugator, cutOrdinary, cutUpper, hCutHaar, hCutMatch, hCutNN, hCutPositive,
    hCutEllG, hCutEllW, hIsolateG, hIsolateW⟩ := hCutAt
  let shifted := conjugateOrdinaryTest conjugator cutOrdinary
  let cutMeasureE := finiteSplitHaar K L vEll m n splitEll splitMeasureE
  let μfF := Function.update μF₀ vEll cutMeasureF
  let μfE := Function.update μE₀ vEll cutMeasureE
  let fixedG := Function.update fixedF vEll shifted
  let beforeG := Function.update fixedF vEll cutOrdinary
  let fixedW := Function.update fixedE vEll cutUpper
  obtain ⟨JF, JE, hJF, hJE, hLocalLevel⟩ :=
    exists_levels_fix_traceTests F E σ (m + 1) r hCyclic hUnram b calF calE
  obtain ⟨UG, hUG₀, hUG, hUGAway, hLevelG, hFiniteG⟩ :=
    ordinaryFiniteTensorLevels K r s distinguished F eF heF heF' (fun v => fixedG v.val) JF hJF
  obtain ⟨rawLevelW, hRawW, hFiniteW⟩ :=
    weilFiniteTensorLevels K L n s v₀ E.Carrier eE heE heE' (hTailW s) hIntegralW fixedW JE hJE
  have hPeriodic := adelicPeriodicSmoothingLevel K W
  reducibly
    have hPeriodicAt := hPeriodic τ (isOfFinOrder_unitGaloisAut K L G σK)
      mInfW mFinW aW hTwistInf rawLevelW hRawW
  obtain ⟨_, levelW, hLevelW, hLevelLe, _, hTwistWeight⟩ := hPeriodicAt
  let levelG := placeTensorLevel K r s UG
  let gG (j : idx) : HeckeAlgebra mFinG :=
    placeTensorTest K r s distinguished F eF heF heF' (fun v => fixedG v.val) (testF j)
  let gW (j : idx) : HeckeAlgebra mFinW :=
    weilPlaceTensorTest K L n s v₀ eE heE heE' (hTailW s) hIntegralW fixedW (testE j)
  have hFixG (j : idx) := hFiniteG (testF j) (hLocalLevel j).1
  have hFixW (j : idx) :=
    biInvariant_antitone hLevelLe hLevelLe (hFiniteW (testE j) (hLocalLevel j).2)
  have hFixG₁ (j : idx) := (hFixG j).1
  have hFixG₂ (j : idx) := (hFixG j).2
  have hFixW₁ (j : idx) := (hFixW j).1
  have hFixW₂ (j : idx) := (hFixW j).2
  reducibly have hTraceClassAtG := fixedLevelCuspidalTraceClass K G hPD hG T iG hiG PUnit iso hcG
  unfold FixedLevelCuspidalTraceClassStatement at hTraceClassAtG
  reducibly have hTraceClassG := hTraceClassAtG mInfG mFinG hProdG aG haG hsG hSmoothG levelG hLevelG
  reducibly have hTraceClassAtW := fixedLevelCuspidalTraceClass K W hPD hW T iW hiW PUnit iso hcW
  unfold FixedLevelCuspidalTraceClassStatement at hTraceClassAtW
  reducibly have hTraceClassW := hTraceClassAtW mInfW mFinW hProdW aW haW hsW hSmoothW levelW hLevelW
  let archF (k : ℕ) (w : InfinitePlace K) := positiveConvolutionPower (archMeasureF w) (archTestF w) k
  let archE (k : ℕ) (w : InfinitePlace K) := positiveConvolutionPower (archMeasureE w) (archTestE w) k
  let floc (j : idx) (k : ℕ) :=
    ordinarySmoothingMatrixFactors K r s distinguished F eF heF heF' (archF k) fixedG (testF j)
  let ploc (j : idx) (k : ℕ) :=
    weilSmoothingMatrixFactors K L n v₀ eE heE heE' (archE k) fixedW (testE j)
  let locG (j : idx) (k : ℕ) (i : Place K) (x : PlaceGroupPoints K G i) :=
    floc j k i (localGLEquiv K n i x)
  let locW (j : idx) (k : ℕ) (i : Place K) (x : PlaceGroupPoints K W i) :=
    ploc j k i (localPointsEquiv K L n i x)
  let lowerWeight (j : idx) (k : ℕ) := adelicSmoothingWeight K G mInfG aG (gG j) k
  let upperWeight (j : idx) (k : ℕ) := adelicSmoothingWeight K W mInfW aW (gW j) k
  have hFactG (j : idx) (k : ℕ) :
      IsAdelicFactorization K S (locG j k) (glIntegralFamily K n) (lowerWeight j k) :=
    ordinarySmoothingMatrixFactors_factorization K r s distinguished F eF heF heF'
      mInfG aG k (archF k) (hPower k).1 fixedG (testF j)
  reducibly
    have hFactW (j : idx) (k : ℕ) :
        IsAdelicFactorization K S (locW j k) (localIntegralFamily K L n) (upperWeight j k) :=
      weilSmoothingMatrixFactors_factorization K L n s v₀ eE heE heE' (hTailW s) hIntegralW
        mInfW aW k (archE k) (hPower k).2.1 fixedW (testE j)
  have hCuspS : (Sum.inr vCusp : Place K) ∈ S := Finset.inr_mem_disjSum.mpr hvCusp
  have hEllS : (Sum.inr vEll : Place K) ∈ S := Finset.inr_mem_disjSum.mpr hvEll
  have hv₀S : (Sum.inr v₀ : Place K) ∈ S := Finset.inr_mem_disjSum.mpr hv₀
  have hLocGCusp (j : idx) (k : ℕ) : locG j k (.inr vCusp) =
      (cuspF : Gc → ℂ) ∘ localGLEquiv K n (.inr vCusp) := by
    simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, fixedG,
      Function.update_of_ne hCusp₀, Function.update_of_ne (Ne.symm hEllCusp), hFixedCusp]
    rfl
  have hLocWCusp (j : idx) (k : ℕ) (x : PlaceGroupPoints K W (.inr vCusp)) :
      locW j k (.inr vCusp) x =
        ∏ t, ψ t (splitWeilLocalCoordinates K L n vCusp m splitCusp x t) := by
    simp only [locW, ploc, weilSmoothingMatrixFactors, fixedW, Function.update_of_ne hCusp₀,
      Function.update_of_ne (Ne.symm hEllCusp), hFixedUpperCusp, Function.comp_apply,
      splitTensor_apply, ← splitGLCoordinates_apply]
    rfl
  have hVanG (j : idx) (k : ℕ) (P : ProperRationalParabolic G) (x y : AdelicGroupPoints K G) :
      ∫ z, lowerWeight j k (x * (z : AdelicGroupPoints K G) * y)
        ∂properParabolicHaarMeasure K G hPD hG P = 0 := by
    let test := adelicSmoothingCompactTest K G mInfG mFinG haG hsG (gG j) k
    have hTest : (test : AdelicGroupPoints K G → ℂ) = lowerWeight j k := rfl
    apply ordinaryAdelicFactorization_radicalVanishing K n (hFactG j k) hPD hG
      (hTest ▸ test.continuous) (hTest ▸ test.hasCompactSupport) hCuspS _ P x y
    rw [hLocGCusp]
    simpa only [Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id] using hCusp
  have hVanW (j : idx) (k : ℕ) (P : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
      ∫ z, upperWeight j k (x * (z : AdelicGroupPoints K W) * y)
        ∂properParabolicHaarMeasure K W hPD hW P = 0 := by
    let test := adelicSmoothingCompactTest K W mInfW mFinW haW hsW (gW j) k
    have hTest : (test : AdelicGroupPoints K W → ℂ) = upperWeight j k := rfl
    exact weilAdelicFactorization_radicalVanishing K n L vCusp m (hFactW j k) hPD hW
      (hTest ▸ test.continuous) (hTest ▸ test.hasCompactSupport) hCuspS splitCusp
      (fun t => ψ t) (hLocWCusp j k) ⟨0, hψ⟩ P x y
  have hLocGEll (j : idx) (k : ℕ) :
      locG j k (.inr vEll) = (shifted : ALocal (.inr vEll) → ℂ) ∘ localGLEquiv K n (.inr vEll) := by
    simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, fixedG,
      Function.update_of_ne hEll₀, Function.update_self]
    rfl
  have hLocWEll (j : idx) (k : ℕ) :
      locW j k (.inr vEll) = (cutUpper : BLocal (.inr vEll) → ℂ) ∘ localPointsEquiv K L n (.inr vEll) := by
    simp only [locW, ploc, weilSmoothingMatrixFactors, fixedW, Function.update_of_ne hEll₀, Function.update_self]
    rfl
  have hSupportG (j : idx) (k : ℕ) (x : AdelicGroupPoints K G)
      (hx : x ∈ tsupport (lowerWeight j k)) :
      IsRegularElliptic (FiniteAdelicGL.localProjection K n vEll
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x))) := by
    apply ordinaryAdelicFactorization_ellipticSupport K n (hFactG j k) hEllS _ x hx
    intro y hy
    rw [hLocGEll] at hy
    exact hCutEllG _ (tsupport_comp_subset_preimage (shifted : ALocal (.inr vEll) → ℂ)
      (localGLHomeomorph K n (.inr vEll)).continuous hy)
  let Φ := cyclicWeilAdelicMap K L n
  let N (x : AdelicGroupPoints K W) := ((List.range (m + 1)).map fun k => adelicAut K (τ ^ k) x).prod
  obtain ⟨upperPlace, completionIso, hIsoCont, hIsoInvCont, hUpperProjection⟩ :=
    splitWeilNormProjection K L n vEll m σK splitEll hShiftEll
  let wEll := upperPlace.val
  have hSupportW (j : idx) (k : ℕ) (x : AdelicGroupPoints K W)
      (hx : x ∈ tsupport (upperWeight j k)) :
      IsRegularElliptic (FiniteAdelicGL.localProjection L n wEll (AdelicGL.finite L n (Φ (N x)))) := by
    have hAt := (hFactW j k).tsupport_atPlace K W hEllS hx
    rw [hLocWEll] at hAt
    have hCut := hCutEllW _ (tsupport_comp_subset_preimage (cutUpper : BLocal (.inr vEll) → ℂ)
      (localPointsHomeomorph K L n (.inr vEll)).continuous hAt)
    dsimp only [Φ, N, τ, wEll]
    have hEq := hUpperProjection x
    dsimp only at hEq
    rw [hEq, generalLinearRingEquiv_isRegularElliptic_iff]
    exact hCut
  let ρG := normalizedPositiveHaarMeasure K G T iG hiG PUnit iso hcG
  let ρW := normalizedPositiveHaarMeasure K W T iW hiW PUnit iso hcW
  let unshiftedTest (j : Bool) :=
    placeTensorTest K r s distinguished F eF heF heF' (fun v => beforeG v.val) (testF (two j))
  let unshifted (j : Bool) := adelicSmoothingWeight K G mInfG aG (unshiftedTest j) 1
  let unshiftedLoc (j : Bool) (i : Place K) (x : PlaceGroupPoints K G i) :=
    ordinarySmoothingMatrixFactors K r s distinguished F eF heF heF' (archF 1) beforeG
      (testF (two j)) i (localGLEquiv K n i x)
  have hBefore (j : Bool) : IsAdelicFactorization K S (unshiftedLoc j) (glIntegralFamily K n) (unshifted j) :=
    ordinarySmoothingMatrixFactors_factorization K r s distinguished F eF heF heF'
      mInfG aG 1 (archF 1) (hPower 1).1 beforeG (testF (two j))
  let zEll := (localGLHomeomorph K n (.inr vEll)).symm conjugator
  have hZEll : localGLEquiv K n (.inr vEll) zEll = conjugator :=
    (localGLHomeomorph K n (.inr vEll)).apply_symm_apply conjugator
  have hConjugate (j : Bool) :
      lowerWeight (two j) 1 = fun x =>
        unshifted j (finitePlacePointInclusion K G vEll zEll * x * (finitePlacePointInclusion K G vEll zEll)⁻¹) := by
    apply (hBefore j).eq_conjugate_of_atFinitePlace K G (hFactG (two j) 1) vEll hEllS zEll
    · rw [hLocGEll]
      funext y
      simp only [unshiftedLoc, ordinarySmoothingMatrixFactors, distinguished, beforeG,
        Function.update_of_ne hEll₀, Function.update_self, Function.comp_apply,
        map_mul, map_inv, hZEll]
      exact conjugateOrdinaryTest_apply conjugator cutOrdinary _
    · intro i _ hi
      cases i with
      | inl w => rfl
      | inr w =>
        have hw : w ≠ vEll := fun h => hi (congrArg Sum.inr h)
        simp only [locG, floc, unshiftedLoc, ordinarySmoothingMatrixFactors, fixedG, beforeG]
        by_cases hw₀ : w = v₀
        · subst w
          simp only [distinguished, Function.update_self]
        · simp only [distinguished, Function.update_of_ne hw₀, Function.update_of_ne hw]
  have hOrbitG (j : Bool) (q : rationalNormOneSubgroup K G)
      (h : ∃ x : normOneSubgroup K G, normOnePositiveAverage K G T iG ρG (lowerWeight (two j) 1)
        (x⁻¹ * q.val * x) ≠ 0) :
      IsTwistedConjugate (rationalNormOneSubgroup K G) (MonoidHom.id _) q.val rG.val := by
    refine hIsolateG j ρG (unshifted j) (unshiftedLoc j) (hBefore j) ?_ ?_ q ?_
    · intro w _
      simp only [unshiftedLoc, ordinarySmoothingMatrixFactors, initialF, beforeG, distinguished]
      rw [Function.update_comm (Ne.symm hEll₀)]
      rfl
    · intro x hx
      apply subset_tsupport
      intro hzero
      apply hx
      change qInfG (infinite K G x) * unshiftedTest j (finite K G x) = 0
      rw [hzero, zero_mul]
    · rwa [← hConjugate j]
  have hOrbitW (j : Bool) (q : rationalNormOneSubgroup K W)
      (h : ∃ x : normOneSubgroup K W, normOnePositiveAverage K W T iW ρW (upperWeight (two j) 1)
        (x⁻¹ * q.val * normOneAut K τ x) ≠ 0) :
      IsTwistedConjugate (rationalNormOneSubgroup K W) (normOneAut K τ) q.val rW.val := by
    refine hIsolateW j ρW (upperWeight (two j) 1) (locW (two j) 1) (hFactW (two j) 1) ?_ ?_ q h
    · intro w _
      simp only [locW, ploc, weilSmoothingMatrixFactors, initialE, fixedW]
      rw [Function.update_comm (Ne.symm hEll₀)]
      rfl
    · intro x hx
      apply subset_tsupport
      intro hzero
      apply hx
      change qInfW (infinite K W x) * gW (two j) (finite K W x) = 0
      rw [hzero, zero_mul]
  let μLocalF : (i : Place K) → Measure (ALocal i)
    | .inl w => archMeasureF w
    | .inr w => μfF w
  let μLocalE : (i : Place K) → Measure (BLocal i)
    | .inl w => archMeasureE w
    | .inr w => μfE w
  let eligible (j : idx) : Prop := j = none ∨ ∃ w : StrictWeight n, j = some (.inl w)
  have hEligible (j : idx) (hj : eligible j) :
      ∀ w, AreConcordant (F := A w) (localGalois K L σK (.inr w)) (m + 1)
        (μF₀ w) (μE₀ w) (initialE j w) (initialF j w) := by
    rcases hj with hj | ⟨w, hj⟩
    · subst j
      exact hCalMatch₀
    · subst j
      exact hElementaryMatch₀ w
  have hUpdate (j : idx) (hj : eligible j) :=
    concordantFiniteFamily_update K L r σK (m + 1) μF₀ μE₀ (initialF j) (initialE j)
      hHaar₀ (hEligible j hj) vEll cutMeasureF cutMeasureE shifted cutUpper
      (hHaar₀ vEll).1 hCutHaar hCutMatch
  have hHaarLocal (i : Place K) (_hi : i ∈ S) :
      (μLocalF i).IsHaarMeasure ∧ (μLocalE i).IsHaarMeasure := by
    cases i with
    | inl w => exact ⟨infiniteMatrixHaar_isHaar K n w, hArchMeasureE w⟩
    | inr w => exact (hUpdate none (Or.inl rfl)).1 w
  have hSwapF (j : idx) :
      Function.update (initialF j) vEll shifted =
        Function.update fixedG v₀ (pullback κF.toHomeomorph (testF j)) :=
    Function.update_comm (Ne.symm hEll₀) _ _ fixedF
  have hSwapE (j : idx) :
      Function.update (initialE j) vEll cutUpper =
        Function.update fixedW v₀ (pullback κE.toHomeomorph (testE j)) :=
    Function.update_comm (Ne.symm hEll₀) _ _ fixedE
  have hMatchLocal (j : idx) (hj : eligible j) (k : ℕ) (i : Place K) (_hi : i ∈ S) :
      AreConcordant (localGalois K L σK i) (m + 1) (μLocalF i) (μLocalE i) (ploc j k i) (floc j k i) := by
    cases i with
    | inl w => exact ((hPower k).2.2 w).1
    | inr w =>
      let localConcordance (f : SchwartzBruhat (Langlands.GeneralLinear n (A w)))
          (φ : SchwartzBruhat (Langlands.GeneralLinear n (B w))) :=
        AreConcordant (F := A w) (localGalois K L σK (.inr w)) (m + 1) (μfF w) (μfE w) φ f
      have hEq := congrArg₂ localConcordance (congrFun (hSwapF j) w) (congrFun (hSwapE j) w)
      exact hEq.mp ((hUpdate j hj).2 w)
  have hLocalPropertiesF (j : idx) (k : ℕ) (i : Place K) (_hi : i ∈ S) :
      Continuous (floc j k i) ∧ HasCompactSupport (floc j k i) := by
    cases i with
    | inl w =>
      let := infiniteMatrix_locallyCompactSpace K n w
      let := infiniteMatrix_secondCountableTopology K n w
      exact positiveConvolutionPower_continuous_hasCompactSupport (archMeasureF w)
        (hLocalArch w).1 (hLocalArch w).2.1 k
    | inr w =>
      let f := Function.update fixedG v₀ (pullback κF.toHomeomorph (testF j)) w
      exact ⟨f.continuous, f.hasCompactSupport⟩
  have hLocalPropertiesW (j : idx) (k : ℕ) (i : Place K) (_hi : i ∈ S) :
      Continuous (ploc j k i) ∧ HasCompactSupport (ploc j k i) := by
    cases i with
    | inl w =>
      let hTopology := infiniteUpperMatrix_topology K n w L σK m (hArch w)
      let := hTopology.1
      let := hTopology.2
      exact positiveConvolutionPower_continuous_hasCompactSupport (archMeasureE w)
        (hLocalArch w).2.2.1 (hLocalArch w).2.2.2 k
    | inr w =>
      let f := Function.update fixedW v₀ (pullback κE.toHomeomorph (testE j)) w
      exact ⟨f.continuous, f.hasCompactSupport⟩
  have hUnitAway (w : FinitePlace K) (hw : (Sum.inr w : Place K) ∉ S) :=
    (hOutside w (fun hh => hw (Finset.inr_mem_disjSum.mpr hh))).2.2
  have hEllCus : IsRegularElliptic (FiniteAdelicGL.localProjection K n vCusp
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n (rG.val : AdelicGroupPoints K G)))) := by
    rw [hCoordG, localProjection_finite_rational]
    exact hEllCuspγ
  have hRationalAt (i : Place K) :
      localGLEquiv K n i (atPlace K G i (rG.val : AdelicGroupPoints K G)) =
        Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) gamma := by
    change localGLEquiv K n i (atPlace K G i (rational K G qG)) = _
    rw [localGLEquiv_atPlace_rational, show qG = (GeneralLinearGroupPoints.rationalEquiv K n).symm gamma from rfl,
      MulEquiv.apply_symm_apply]
  let : MeasurableSpace (PlaceGroupPoints K G (.inr vCusp)) := borel _
  let : BorelSpace (PlaceGroupPoints K G (.inr vCusp)) := ⟨rfl⟩
  have hOrdinaryCalibrationOverK := @ordinaryTensorCalibrationTrace.{0} K fK nK n
  unfold OrdinaryTensorCalibrationTraceStatement at hOrdinaryCalibrationOverK
  reducibly
    have hOrdinaryCalibrationAtGroup := @hOrdinaryCalibrationOverK hPD hG
      T iG hiG hIndexG PUnit (inferInstanceAs (Fintype PUnit)) iso hcG hRightG
  reducibly
    have hOrdinaryCalibrationAtMeasures :=
      @hOrdinaryCalibrationAtGroup mInfG hmInfG mFinG hFinG hProdG
  reducibly
    have hOrdinaryCalibrationAtLevel :=
      hOrdinaryCalibrationAtMeasures aG haG hsG levelG hLevelG
  reducibly
    have hOrdinaryCalibrationAtTensor :=
      hOrdinaryCalibrationAtLevel (gG none) (hFixG₁ none) (hFixG₂ none)
  reducibly have hOrdinaryCalibration := hOrdinaryCalibrationAtTensor hTraceClassG
  reducibly
    have hOrdinaryCalibrationAtOrbit := hOrdinaryCalibration (hVanG none 0) vEll vCusp rG (hSupportG none 1)
      (hOrbitG false) hEllCus S hCuspS (glIntegralFamily K n) (locG none 1) (hFactG none 1)
  have hCalibrationAtDistinguished (x : PlaceGroupPoints K G (.inr v₀)) :
      locG none 1 (.inr v₀) x = calF (κF (localGLEquiv K n (.inr v₀) x)) := by
    simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, Function.update_self,
      pullback_apply, testF, lowerTraceTest]
    rfl
  have hCalNonzero := by
    refine hOrdinaryCalibrationAtOrbit ?_ ?_ ?_ ?_ ?_
    · intro i hi x
      cases i with
      | inl w => exact ((hPower 1).2.2 w).2.1 _
      | inr w =>
        have hw : w ≠ vCusp := fun h =>
          (@Finset.ne_of_mem_erase (Place K) (Classical.decEq _) S (.inr vCusp) (.inr w) hi)
            (congrArg Sum.inr h)
        by_cases h : w = v₀
        · subst w
          rw [hCalibrationAtDistinguished]
          have hNN := Complex.nonneg_iff.mp (hCalSign (κF (localGLEquiv K n (.inr v₀) x)))
          exact ⟨hNN.1, hNN.2.symm⟩
        · by_cases he : w = vEll
          · subst w
            rw [hLocGEll]
            have hNN := Complex.nonneg_iff.mp (hCutNN (localGLEquiv K n (.inr vEll) x))
            exact ⟨hNN.1, hNN.2.symm⟩
          · have hNN := Complex.nonneg_iff.mp ((hFixedPositive w hw).1 (localGLEquiv K n (.inr w) x))
            simpa only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, fixedG,
              Function.update_of_ne h, Function.update_of_ne he] using And.intro hNN.1 hNN.2.symm
    · intro i hi
      cases i with
      | inl w =>
        have hAt : localGLEquiv K n (.inl w)
            (atPlace K G (.inl w) (rG.val : AdelicGroupPoints K G)) = target w := hRationalAt (.inl w)
        change 0 < (archF 1 w (localGLEquiv K n (.inl w) (atPlace K G (.inl w) rG.val))).re
        rw [hAt]
        exact ((hPower 1).2.2 w).2.2
      | inr w =>
        let x := atPlace K G (.inr w) (rG.val : AdelicGroupPoints K G)
        change 0 < (locG none 1 (.inr w) x).re
        have hAt : localGLEquiv K n (.inr w) x = gammaAt w := hRationalAt (.inr w)
        have hw : w ≠ vCusp := fun h =>
          (@Finset.ne_of_mem_erase (Place K) (Classical.decEq _) S (.inr vCusp) (.inr w) hi)
            (congrArg Sum.inr h)
        by_cases h : w = v₀
        · subst w
          have hValue : calF (κF (gammaAt v₀)) = 1 := hCalValue
          rw [hCalibrationAtDistinguished, hAt, hValue, Complex.one_re]
          exact zero_lt_one
        · by_cases he : w = vEll
          · subst w
            rw [hLocGEll, Function.comp_apply, hAt]
            exact (Complex.pos_iff.mp hCutPositive).1
          · have hValue : locG none 1 (.inr w) x = fixedF w (localGLEquiv K n (.inr w) x) := by
              simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, fixedG,
                Function.update_of_ne h, Function.update_of_ne he]
            rw [hValue, hAt, (hFixedPositive w hw).2, Complex.one_re]
            exact zero_lt_one
    · intro i hi
      cases i with
      | inl w => exact (hi (hInfS w)).elim
      | inr w => exact (hOutside w (fun hw => hi (Finset.inr_mem_disjSum.mpr hw))).1
    · rw [hLocGCusp]
      exact cuspF.continuous.comp (localGLHomeomorph K n (.inr vCusp)).continuous
    · rw [hLocGCusp]
      exact rationalCuspFactor_nonvanishing K n vCusp gamma cuspF hEllCuspγ.1 hCuspOrbital
  have hMomentsAtGroups := uniformConcordantSmoothingMoments hGlobal
    generalLinearBaseChangeTraceComparison K L σK (m + 1) hCyclicK n hPD hG hW
  reducibly
    have hMomentsAtTori := @hMomentsAtGroups T iG hiG hIndexG iW hiW hIndexW
      PUnit (inferInstanceAs (Fintype PUnit)) iso hcG hcW hRightW hRightG
  reducibly
    have hMomentsAtUnits := hMomentsAtTori hUnit hFix S hInfS μLocalF μLocalE hHaarLocal
  have hMomentsAtAway := hMomentsAtUnits
    (fun w hw ρlow ρup hlow hup => @hUnitAway w hw ρlow ρup hlow hup)
  reducibly have hMomentsAtPlaces := hMomentsAtAway hΘ hΘQ
  reducibly
    have hMomentsAtW := @hMomentsAtPlaces mInfW hmInfW mFinW hFinW hProdW aW haW hsW
      levelW hLevelW
  reducibly
    have hMomentsAtG := @hMomentsAtW mInfG hmInfG mFinG hFinG hProdG aG haG hsG
      levelG hLevelG
  reducibly have hMomentsAtLevels := hMomentsAtG hTraceClassW hTraceClassG hΘHaar hTwistWeight
  obtain ⟨c, hc, hMoments⟩ := hMomentsAtLevels
  reducibly
    have hAllMomentsAt (j : idx) (hj : eligible j) (k : ℕ) :=
      hMoments (gW j) (gG j) (hFixW₁ j) (hFixW₂ j) (hFixG₁ j) (hFixG₂ j)
        k (ploc j (k + 1)) (floc j (k + 1)) (hLocalPropertiesW j (k + 1)) (hLocalPropertiesF j (k + 1))
        (hMatchLocal j hj (k + 1)) (hVanW j k) (hVanG j k) wEll vEll
  have hAllMomentsSupported (j : idx) (hj : eligible j) (k : ℕ) :=
    hAllMomentsAt j hj k (hSupportW j (k + 1)) (hSupportG j (k + 1))
  reducibly
    have hAllMoments (j : idx) (hj : eligible j) (k : ℕ) :=
      hAllMomentsSupported j hj k (hFactW j (k + 1)) (hFactG j (k + 1))
  have hCompactW := (weilCuspidalSpectralTransport K L r hPD hW T iW hiW PUnit iso hcW).1
  have hOneW := weilCuspidalMultiplicityOne K L r hPD hW T iW hiW PUnit iso hcW
  let fixedWL (w : FinitePlace K) :=
    pullback (localPointsHomeomorph K L n (.inr w)).toHomeomorph (fixedW w)
  let exteriorW := finiteSchwartzTensorExterior K W s (fun w => localIntegralFamily K L n (.inr w)) v₀ fixedWL
  let ambientW : Measure (AdelicGroupPoints K W) := Measure.haar
  let ambientG : Measure (AdelicGroupPoints K G) := Measure.haar
  have hSphericalComparison := @cuspidalSphericalTraceComparison.{0, u, v}
  unfold CuspidalSphericalTraceComparisonStatement at hSphericalComparison
  reducibly
    have hSphericalLevels := @hSphericalComparison
      hLocalG weilGeneralLinearCuspidalSummandRealization hLocalW
      K _ _ (compactSpace_adeleQuotient K) L _ _ (compactSpace_adeleQuotient L) _ _ σK r hPD hW
      T iW hiW hIndexW PUnit _ iso hcW hRightW T iG hiG hIndexG PUnit _ iso hcG hRightG
      mInfW hmInfW mFinW hFinW ambientW
      (inferInstanceAs ((Measure.haar : Measure (AdelicGroupPoints K W)).IsHaarMeasure)) hInvW hProdW
      mInfG hmInfG mFinG hFinG ambientG
      (inferInstanceAs ((Measure.haar : Measure (AdelicGroupPoints K G)).IsHaarMeasure)) hInvG hProdG
      aW haW hsW aG haG hsG
      hSymmW hSymmG levelW hLevelW s distinguished p hp F E hAlgebra hScalarTower σ (m + 1) hCyclic hUnram b hb
      eF heF heF' eE heE heE' hTwist (fun w : s => fixedG w.val) UG hUG
  have hUGAway₂ := fun w hw => (hUGAway w hw).2
  reducibly
    have hSphericalAtLevel := hSphericalLevels
      (fun w hw x a ha => hUGAway₂ w hw ⟨a, ha⟩ x)
  reducibly have hSphericalAnalytic := hSphericalAtLevel hTraceClassW hTraceClassG
  have hSphericalMultiplicity := hSphericalAnalytic (by
    intro f hf
    reducibly exact hCompactW f hf)
  have hSphericalAtTwist := hSphericalMultiplicity (by reducibly exact hOneW)
  reducibly have hSphericalTensors := hSphericalAtTwist hΘ hΘQ hΘHaar hTwistWeight
  have hSphericalWithExterior := hSphericalTensors (by
    intro j x k hk
    have hk' := hk
    rw [hUG₀] at hk'
    exact (hLocalLevel (some j)).1.2 ⟨_, hk'⟩ x)
    (fun j => gW (some j)) exteriorW
  have hSphericalWithEvaluation := hSphericalWithExterior (fun j => (hFixW (some j)).2)
  have hSphericalWeights := hSphericalWithEvaluation (by
    intro j x
    have hEval := weilPlaceTensorTest_finite_eq_local_mul_exterior K L n s v₀ eE heE heE'
      (hTailW s) hIntegralW fixedW hv₀ (testE (some j)) x
    have hCoordinates :
        twistedLocalModelCoordinates K L n v₀ eE heE heE' (atPlace K W (.inr v₀) x) =
          κE (localPointsEquiv K L n (.inr v₀) (atPlace K W (.inr v₀) x)) := rfl
    dsimp only at hEval
    rw [hCoordinates] at hEval
    have hGoal : gW (some j) (finite K W x) =
        testE (some j) (κE (localPointsEquiv K L n (.inr v₀) (atPlace K W (.inr v₀) x))) *
          exteriorW (finite K W x) := hEval
    dsimp only [testE, upperTraceTest] at hGoal
    reducibly exact hGoal)
    (finiteSchwartzTensorExterior_mul_ofPlace K W s (fun w => localIntegralFamily K L n (.inr w)) fixedWL hv₀)
    (c : ℂ)
  have hSpherical := hSphericalWeights (by
    intro weight k
    have hMoment := (hAllMoments (some (.inl weight)) (Or.inr ⟨weight, rfl⟩) k).1
    dsimp only [gG, gW, testF, testE, lowerTraceTest, upperTraceTest, Sum.elim] at hMoment ⊢
    refine Eq.trans ?_ (hMoment.trans ?_)
    · set_option backward.isDefEq.respectTransparency true in
        set_option backward.isDefEq.respectTransparency.types true in
          with_reducible rfl
    · set_option backward.isDefEq.respectTransparency true in
        set_option backward.isDefEq.respectTransparency.types true in
          with_reducible rfl) spherical
  have hCalibrationTrace := (hAllMoments none (Or.inl rfl) 0).2 rfl
  let : MeasurableSpace (PlaceGroupPoints K G (.inr v₀)) := borel _
  let : BorelSpace (PlaceGroupPoints K G (.inr v₀)) := ⟨rfl⟩
  let : MeasurableSpace (PlaceGroupPoints K W (.inr v₀)) := borel _
  let : BorelSpace (PlaceGroupPoints K W (.inr v₀)) := ⟨rfl⟩
  let vF := ordinaryLocalModelCoordinates K n v₀ eF heF heF'
  let vE := twistedLocalModelCoordinates K L n v₀ eE heE heE'
  let modelF := (sphericalHaar F r).map vF.symm
  let modelE := (sphericalHaar E r).map vE.symm
  let : modelF.IsHaarMeasure := vF.symm.isHaarMeasure_map (sphericalHaar F r)
  let : modelE.IsHaarMeasure := vE.symm.isHaarMeasure_map (sphericalHaar E r)
  have hDistinctG (j : Bool) : locG (two j) 1 (.inr v₀) = (testF (two j) : _ → ℂ) ∘ vF := by
    funext x
    simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, Function.update_self, pullback_apply]
    rfl
  have hDistinctW (j : Bool) : locW (two j) 1 (.inr v₀) = (testE (two j) : _ → ℂ) ∘ vE := by
    funext x
    simp only [locW, ploc, weilSmoothingMatrixFactors, Function.update_self, pullback_apply]
    rfl
  refine rationalCalibrationTransport K L v₀ n σK F.Carrier E.Carrier σ (m + 1)
    eF eE heF heF' heE heE' hTwist gamma delta (sphericalHaar F r) (sphericalHaar E r)
    (fun j => testF (two j)) (fun j => testE (two j)) hCalAt ?_
  intro ηG hHaarηG hRightηG ηW hHaarηW hRightηW νG νW hCompatG hCompatW
  let : DecidableEq (Place K) := Classical.decEq _
  have hId : (normOneAut K (1 : Aut G)).toMonoidHom = MonoidHom.id (normOneSubgroup K G) :=
    normOneOne_eq_id K G
  let isolatesOrdinaryOrbit (θ : normOneSubgroup K G →* normOneSubgroup K G) :=
    ∀ (j : Bool) (q : rationalNormOneSubgroup K G),
      (∃ x : normOneSubgroup K G, normOnePositiveAverage K G T iG ρG (lowerWeight (two j) 1)
        (x⁻¹ * q.val * θ x) ≠ 0) →
      IsTwistedConjugate (rationalNormOneSubgroup K G) θ q.val rG.val
  have hOrbitGOne : isolatesOrdinaryOrbit (normOneAut K (1 : Aut G)).toMonoidHom := by
    have hOrbit : isolatesOrdinaryOrbit (MonoidHom.id _) := by
      intro j q h
      apply hOrbitG j q
      simpa only [MonoidHom.id_apply] using h
    exact hId.symm ▸ hOrbit
  let commutesAtNorm (θ : normOneSubgroup K G →* normOneSubgroup K G) :=
    ∀ x y : twistedCentralizer θ rG.val, x * y = y * x
  reducibly
    have hCommGOne : commutesAtNorm (normOneAut K (1 : Aut G)).toMonoidHom :=
      (congrArg commutesAtNorm hId).mpr hCommG
  have hOffG (i : Place K) (hi : i ∈ S.erase (.inr v₀)) :
      locG (two true) 1 i = locG (two false) 1 i := by
    cases i with
    | inl w => rfl
    | inr w =>
      have hw : w ≠ v₀ := fun h => (Finset.ne_of_mem_erase hi) (congrArg Sum.inr h)
      simp only [locG, floc, ordinarySmoothingMatrixFactors, distinguished, Function.update_of_ne hw]
  have hOffW (i : Place K) (hi : i ∈ S.erase (.inr v₀)) :
      locW (two true) 1 i = locW (two false) 1 i := by
    cases i with
    | inl w => rfl
    | inr w =>
      have hw : w ≠ v₀ := fun h => (Finset.ne_of_mem_erase hi) (congrArg Sum.inr h)
      simp only [locW, ploc, weilSmoothingMatrixFactors, Function.update_of_ne hw]
  have hCalibratedComparison := @calibratedSingleOrbitSmoothingTrace.{0}
  unfold CalibratedSingleOrbitSmoothingTraceStatement at hCalibratedComparison
  reducibly
    have hCalibratedAtLevels := @hCalibratedComparison
      K fK nK L fL nL hKL hDim σK (m + 1) hCyclicK n hPD hG hW
      T iG hiG hIndexG iW hiW hIndexW PUnit _ iso hcG hcW hRightG hRightW hFix hΘ hΘQ
      mInfG hmInfG mFinG hFinG hProdG aG haG hsG levelG hLevelG
      mInfW hmInfW mFinW hFinW hProdW aW haW hsW levelW hLevelW
  reducibly
    have hCalibratedAtTests := hCalibratedAtLevels hTraceClassG hTraceClassW
      hΘHaar hTwistWeight
      (fun j => gG (two j)) (fun j => gW (two j))
      (fun j => hFixG₁ (two j)) (fun j => hFixG₂ (two j))
      (fun j => hFixW₁ (two j)) (fun j => hFixW₂ (two j))
  reducibly
    have hCalibratedAtVanishing := hCalibratedAtTests
      (fun j => hVanG (two j) 0) (fun j => hVanW (two j) 0) vEll wEll
  have hCalibratedAtSupports := hCalibratedAtVanishing
    (fun j => hSupportG (two j) 1) (fun j => hSupportW (two j) 1)
  reducibly
    have hCalibratedAtOrbits := hCalibratedAtSupports
      rG rW hOrbitGOne hOrbitW hCommGOne hCommW v₀
  reducibly
    have hCalibratedAtModels := @hCalibratedAtOrbits
      modelF (vF.symm.isHaarMeasure_map (sphericalHaar F r))
      modelE (vE.symm.isHaarMeasure_map (sphericalHaar E r))
  dsimp only [normOneFinitePlaceDecomposition_symm_fst] at hCalibratedAtModels
  have hCalibratedAtPlace := @hCalibratedAtModels
    ηG hRightηG hHaarηG.toIsFiniteMeasureOnCompacts hHaarηG.toIsOpenPosMeasure
    ηW hRightηW hHaarηW.toIsFiniteMeasureOnCompacts hHaarηW.toIsOpenPosMeasure
    νG νW hCompatG hCompatW S hv₀S
  reducibly
    have hCalibratedTrace := hCalibratedAtPlace
      (glIntegralFamily K n) (localIntegralFamily K L n)
      (fun j : Bool => locG (two j) 1) (fun j : Bool => locW (two j) 1)
      (fun j => hFactG (two j) 1) (fun j => hFactW (two j) 1) hOffG hOffW
      (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')
  have hCalibratedWithTraces := hCalibratedTrace (by
    intro j
    cases j
    · dsimp only [two, gG, gW] at hCalibrationTrace ⊢
      refine Eq.trans ?_ (hCalibrationTrace.trans ?_)
      · set_option backward.isDefEq.respectTransparency true in
          set_option backward.isDefEq.respectTransparency.types true in
            with_reducible rfl
      · set_option backward.isDefEq.respectTransparency true in
          set_option backward.isDefEq.respectTransparency.types true in
            with_reducible rfl
    · dsimp only [two, gG, gW, testF, testE, lowerTraceTest, upperTraceTest, Sum.elim] at hSpherical ⊢
      refine Eq.trans ?_ (hSpherical.trans ?_)
      · set_option backward.isDefEq.respectTransparency true in
          set_option backward.isDefEq.respectTransparency.types true in
            with_reducible rfl
      · set_option backward.isDefEq.respectTransparency true in
          set_option backward.isDefEq.respectTransparency.types true in
            with_reducible rfl)
  have hCalibrated := hCalibratedWithTraces (by
    set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
        with_reducible exact hCalNonzero)
  simp only [hDistinctG, hDistinctW] at hCalibrated
  exact hCalibrated

end SphericalAssembly

/-- The exact spherical fundamental lemma follows from the global matching
theorem and the twisted local trace factorization on the Weil restriction.
The ordinary local trace factorization is supplied by
`generalLinearCuspidalLocalComponentTrace`. -/
def FundamentalLemmaFromTraceInputsStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{0} →
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{0, 0} →
  FundamentalLemmaStatement.{u, v}

theorem fundamentalLemmaFromTraceInputs : FundamentalLemmaFromTraceInputsStatement.{u, v} := by
  intro matching twisted
  exact fundamentalLemmaFromRationalConcordance
    (rationalSphericalConcordanceNearElliptic_of_auxiliaryPairs
      (rationalPointwise_of_globalTraceInputs matching
        generalLinearCuspidalLocalComponentTrace.{0, 0} twisted))

end Langlands.TraceFormula
