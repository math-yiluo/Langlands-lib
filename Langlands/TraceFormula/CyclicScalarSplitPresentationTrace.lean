import Langlands.TraceFormula.CyclicScalarUpperGroupedPresentationFactor
import Langlands.TraceFormula.CyclicSplitFiniteTest
import Langlands.BaseChange.SplitPlaceUpperTrace
import Langlands.BaseChange.SplitTensorTwistedTraceProof

/-! # The trace of a fixed upper summand on split matched arrays -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct
  Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uW
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance splitTraceBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance splitTraceBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance splitTraceMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitTraceMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance splitTraceBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance splitTraceWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance splitTraceWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance splitTraceWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance splitTraceBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance splitTraceWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem splitTraceWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => splitTraceWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "α" => unitGaloisAut K L G σ
set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "Fv[" v "]" => (v : Vf).adicCompletion K
set_option hygiene false in
local notation "Ev[" v "]" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K α (.inr v)

private local instance splitTraceMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance splitTraceMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance splitTraceBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance splitTraceBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance splitTraceUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance splitTraceUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance splitTraceUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance splitTraceUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance splitTraceUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance splitTraceUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance splitTraceWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (splitTraceUpperMatrixLC K L r v)

private local instance splitTraceWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := splitTraceUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance splitTraceBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance splitTraceWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance splitTraceBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance splitTraceWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance splitTraceRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance splitTraceContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance splitTraceSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance splitTraceFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance splitTraceRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance splitTraceLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

section Upper

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uW} R) (Φ : R.Space →ₗ[ℂ] SE) (p : Vf) (m : ℕ)
  (X : CyclicSplitFiniteCoordinates K L p σ m) (q : FinitePlacesAbove L p)

private local instance : T2Space (FiniteLocalGL K n p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) n
private local instance : LocallyCompactSpace (FiniteLocalGL K n p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) n
private local instance : TotallyDisconnectedSpace (FiniteLocalGL K n p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) n

set_option hygiene false in
local notation "π" => splitPlaceComponent p P q

/-- For a fixed summand presenting a stable cusp, the local twisted trace of every
split matched array is a fixed nonzero multiple of the trace of the lower test
against the pullback of the component at `q`. -/
def CyclicScalarSplitPresentationTraceStatement : Prop :=
  (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val → R.isoClass.IsGaloisStable σ →
  (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) →
  (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsAdmissible) →
  ∃ (hA : IsAdmissible π), (π).IsIrreducible ∧ ∃ a : ℂ, a ≠ 0 ∧
    ∀ (f : SchwartzBruhat (FiniteLocalGL K n p))
      (M : CyclicSplitFiniteTest K L p σ m n X f),
      twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
        ((C.twist Q).A p).toLinearMap
        (weilSpectralFiniteTest K L r p (finiteWeilProductTest K L n p M.upper)) =
      a * Character.distribution (finiteIntegralHaar K n p) π hA f

set_option maxHeartbeats 15000000 in
/-- Transport the fixed summand's intertwiner to the tensor product of its presented
components and apply the split tensor trace identity. -/
theorem cyclicScalarSplitPresentationTrace :
    CyclicScalarSplitPresentationTraceStatement K L r σ mF mL D C Q R P Φ p m X q := by
  intro hΦ hRange hStable hI hA
  have hs := algebraMap_surjective_of_coordinates p X.place X.algebraEquiv X.component q
  have hπA : IsAdmissible π := by
    rw [splitPlaceComponent_eq_comp_fieldEquiv p P q hs]
    exact isAdmissible_comp_continuousMulEquiv _ _ (hA q)
  have hπI : (π).IsIrreducible := by
    rw [splitPlaceComponent_eq_comp_fieldEquiv p P q hs]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr (hI q)
  obtain ⟨hτ, B, hTrace⟩ := cyclicScalarUpperGroupedPresentationFactor K L r σ mF mL D C
    Q R P Φ p hΦ hRange hI hA
  have hSplit := splitPlaceUpperTrace.{u, u, uW} K L p σ m r R P hStable hI splitTensorTwistedTrace
    X.place X.algebraEquiv X.component X.shift (X.place.symm q) q
    (X.place.apply_symm_apply q).symm hπA
  obtain ⟨a, ha, hT⟩ := hSplit.2.2 hτ B
  refine ⟨hπA, hπI, a, ha, fun f M => (hTrace _).trans ?_⟩
  let : (finiteWeilProductHaar K L n p).IsHaarMeasure := finiteWeilProductHaar_isHaar K L n p
  exact hT (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p)
    (CyclicSplitFiniteCoordinates.isSplitProductHaar K L p σ m n X) f M.factors M.upper _ M.matched

end Upper
end Langlands.TraceFormula
