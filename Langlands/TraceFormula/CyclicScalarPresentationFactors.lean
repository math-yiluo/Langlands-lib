import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.CuspidalPresentationLocalOccurrence
import Langlands.TraceFormula.LocalFactorTraceCoordinates
import Langlands.TraceFormula.RegularMatchedFiniteTensor
import Langlands.Automorphic.CuspidalSlicePresentation

/-! # The trace factors in arithmetic cuspidal presentation coordinates -/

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
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance presentationFactorBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance presentationFactorBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance presentationFactorMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance presentationFactorMatrixBorel {R : Type*} [CommRing R]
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

private local instance presentationFactorBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance presentationFactorWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance presentationFactorWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance presentationFactorWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance presentationFactorBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance presentationFactorWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem presentationFactorWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => presentationFactorWeilCentral K L r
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

private local instance presentationFactorMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance presentationFactorMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance presentationFactorBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance presentationFactorBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance presentationFactorUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance presentationFactorUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance presentationFactorUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance presentationFactorUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance presentationFactorUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance presentationFactorUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance presentationFactorWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (presentationFactorUpperMatrixLC K L r v)

private local instance presentationFactorWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := presentationFactorUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance presentationFactorBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance presentationFactorWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance presentationFactorBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance presentationFactorWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance presentationFactorRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance presentationFactorContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance presentationFactorSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance presentationFactorFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance presentationFactorRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance presentationFactorLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

section Lower

variable [CompactSpace (AdeleQuotient K)] (Q : D.ordinary) (R : CuspidalOperatorRealization K r)
  (P : CuspidalSpectralPresentation.{u, uV} R) (Φ : R.Space →ₗ[ℂ] SF) (v : Vf)

set_option hygiene false in
local notation "fρ" => (C.lower Q).ρ v
set_option hygiene false in
local notation "πv" => (P.localComponent v).representation

private local instance presentationFactorBaseMatrixLC : LocallyCompactSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.1
private local instance presentationFactorBaseMatrixTD : TotallyDisconnectedSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.2.1
private local instance presentationFactorBaseMatrixT2 : T2Space (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).1

/-- A presented arithmetic local component in a lower summand has the same
ordinary trace as the selected factor of its restricted decomposition. -/
def CyclicScalarLowerPresentationFactorStatement : Prop :=
  (∀ f : R.Space, IsGeneralLinearFormClass K r Z zF (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.val →
  (P.localComponent v).IsIrreducible → ∀ hπ : IsAdmissible πv,
    ∀ f : SchwartzBruhat (FiniteLocalGL K n v),
      Character.distribution (μF v) fρ ((C.lower Q).admissible v) (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) πv hπ f

theorem cyclicScalarLowerPresentationFactor :
    CyclicScalarLowerPresentationFactorStatement K L r σ mF mL D C Q R P Φ v := by
  intro hΦ hQ hi hπ
  let m := finiteIntegralHaar K n v
  let : m.IsHaarMeasure := finiteIntegralHaar_isHaar K n v
  let d : PlaceGroupPoints K G (.inr v) ≃ₜ* FiniteLocalGL K n v := localGLHomeomorph K n (.inr v)
  obtain ⟨j, hj, -, hjQ, hjCov⟩ :=
    generalLinearCuspidalPresentationLocalOccurrence K r parabolicDynamic Z zF hiF PUnit zIso hcF
      R Φ Q.val P v hΦ hQ
  have h := isAdmissible_comp_continuousMulEquiv πv d hπ
  have hI := (isIrreducible_comp_continuousMulEquiv_iff πv d).mpr hi
  obtain ⟨E⟩ := (C.lower Q).localUniqueness v _ ((πv).comp d.toMonoidHom) h.1 hI j hj hjQ hjCov
  exact localFactor_distribution_eq d m fρ ((C.lower Q).admissible v) πv hπ E

end Lower

section Upper

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uV} R) (Φ : R.Space →ₗ[ℂ] SE)
  (v : Vf) (q : FinitePlacesAbove L v) (hq : ∀ q' : FinitePlacesAbove L v, q' = q)

set_option hygiene false in
local notation "Fv" => v.adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in
local notation "Mv" => GeneralLinear n Ev
set_option hygiene false in
local notation "αv" => localGalois K L σ (.inr v)
set_option hygiene false in
local notation "c" => uniqueFiniteLocalMatrixEquiv K L n v q hq
set_option hygiene false in
local notation "ρv" => (P.localComponent q.1).representation
set_option hygiene false in
local notation "τv" => (ρv).comp (c).toMonoidHom
set_option hygiene false in
local notation "fρ" => (C.upper Q).ρ v

/-- At a place with one upper extension place, the twisted factor on the fixed
Weil summand supplies a matrix intertwiner on the presented representation.
Their twisted traces agree for every test, with the prescribed finite Haar. -/
def CyclicScalarUpperPresentationFactorStatement : Prop :=
  (∀ f : R.Space, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  (P.localComponent q.1).IsIrreducible → (P.localComponent q.1).IsAdmissible →
  ∃ (hτ : IsAdmissible (τv)) (B : SigmaIntertwiner (αv) n (τv)),
    ∀ φ : SchwartzBruhat Mv,
      twistedDistribution (μE v) fρ ((C.upper Q).admissible v) ((C.twist Q).A v).toLinearMap
        (weilSpectralFiniteTest K L r v φ) =
      twistedDistribution (finiteWeilProductHaar K L n v) (τv) hτ B.toLinearMap φ

set_option maxHeartbeats 11500000 in
theorem cyclicScalarUpperPresentationFactor :
    CyclicScalarUpperPresentationFactorStatement K L r σ mF mL D C Q R P Φ v q hq := by
  intro hΦ hQ hρI hρA
  let : IsAffine (W).X.left := presentationFactorWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := presentationFactorWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := presentationFactorWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    presentationFactorWeilUnimodular K L r
  let : ∀ v : Vf, LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
    presentationFactorWeilLC K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    presentationFactorWeilTD K L r
  let : ∀ p : Vf, (μE p).IsHaarMeasure := presentationFactorWeilFiniteHaar K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  obtain ⟨ht2, hlc, htd, -⟩ := FiniteAdelicGL.localGL_flathTopology q.1 r
  let : T2Space (FiniteLocalGL L n q.1) := ht2
  let : LocallyCompactSpace (FiniteLocalGL L n q.1) := hlc
  let : TotallyDisconnectedSpace (FiniteLocalGL L n q.1) := htd
  let d : PlaceGroupPoints K W (.inr v) ≃ₜ* Mv := localPointsHomeomorph K L n (.inr v)
  let m := finiteWeilProductHaar K L n v
  let : m.IsHaarMeasure := finiteWeilProductHaar_isHaar K L n v
  have hτA : IsAdmissible (τv) := isAdmissible_comp_continuousMulEquiv ρv (c) hρA
  have hτI : Representation.IsIrreducible (τv) :=
    (isIrreducible_comp_continuousMulEquiv_iff ρv (c)).mpr hρI
  have ho := weilCuspidalPresentationLocalOccurrence_unique K L r parabolicDynamic hGE Z zE
      hiE PUnit zIso hcE R Φ Q.1.val P v q hq hΦ hQ
  obtain ⟨j, hj, -, hjQ, hjCov⟩ := ho
  have h := isAdmissible_comp_continuousMulEquiv (τv) d hτA
  have hI := (isIrreducible_comp_continuousMulEquiv_iff (τv) d).mpr hτI
  have hCov : ∀ g x, j (((τv).comp d.toMonoidHom) g x) = πE (ofPlace K W (.inr v) g) (j x) :=
    hjCov
  have hEq := (C.upper Q).localUniqueness v _ ((τv).comp d.toMonoidHom) h.1 hI j hj hjQ hCov
  have hd (x : PlaceGroupPoints K W (.inr v)) : d (θ v x) = entrywiseAut (αv) n (d x) :=
    localPointsEquiv_twist K L σ n (.inr v) x
  obtain ⟨B, hB⟩ := localFactorTwistedTraceCoordinates d m fρ ((C.upper Q).admissible v)
    (τv) hτA hEq (θ v).toMulEquiv (entrywiseAut (αv) n) hd ((C.twist Q).A v)
  exact ⟨hτA, B, hB⟩

end Upper

section TestDetection

variable (Q : Fixed) (l : ℕ)

/-- A matched archimedean convolution pair can be chosen to make the twisted
archimedean factor of a given fixed summand nonzero. -/
theorem exists_cyclicScalarUpperArchimedeanTraceDetection
    (hσ : IsCyclicAlgebra σ l) (hl : 2 ≤ l) (hun : IsUnramifiedAtInfinitePlaces K L)
    (hmF : ∀ a, (mF a).IsHaarMeasure) (hmL : ∀ w, (mL w).IsHaarMeasure) :
    ∃ A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL,
      let b := (archimedeanConvolutionValue L n mL A.upper : InfiniteAdelicGL L n → ℂ) ∘ dE
      ∃ hb : Integrable b μ∞E,
        let R := C.upper Q
        let B := integratedIsometricAction μ∞E R.σ R.archNorm R.archMeas b hb
        IsTraceClass (E := R.H) B ∧ operatorTrace (E := R.H) (B ∘L (C.twist Q).AInf) ≠ 0 := by
  let : ∀ w, (mL w).IsHaarMeasure := hmL
  let R := C.upper Q
  obtain ⟨j, -, hj⟩ := R.archOccurrence
  exact exists_matchedWeilArchimedeanTraceDetection K L r σ l parabolicDynamic hGE
    Z zE hiE PUnit zIso hcE mF mL R.σ R.archNorm R.archMeas hσ hl hun hmF
    R.archCont R.archIrreducible j hj (C.twist Q).AInf (C.twist Q).AInf_bijective.surjective

variable (v : Vf)

set_option hygiene false in
local notation "Fv" => v.adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in
local notation "Mv" => GeneralLinear n Ev
set_option hygiene false in
local notation "αv" => localGalois K L σ (.inr v)

set_option maxHeartbeats 11500000 in
/-- At any finite place a regular matched tensor can be chosen to make the
twisted factor of the given fixed upper summand nonzero. -/
theorem exists_cyclicScalarUpperRegularFiniteTest
    (hNV : TwistedTraceRegularNonvanishingStatement.{u, u, u}) (hσ : IsCyclicAlgebra σ l) :
    ∃ (a : ∀ q : FinitePlacesAbove L v, SchwartzBruhat (FiniteLocalGL L n q.1))
      (f : SchwartzBruhat (FiniteLocalGL K n v)),
      let φ := finiteWeilProductTest K L n v a
      IsSigmaRegularSupported (F := Fv) (αv) l φ ∧ IsRegularSupported f ∧
      AreConcordant (F := Fv) (αv) l (finiteIntegralHaar K n v) (finiteWeilProductHaar K L n v) φ f ∧
      twistedDistribution (μE v) ((C.upper Q).ρ v) ((C.upper Q).admissible v)
        ((C.twist Q).A v).toLinearMap (weilSpectralFiniteTest K L r v φ) ≠ 0 := by
  let d : PlaceGroupPoints K W (.inr v) ≃ₜ* Mv := localPointsHomeomorph K L n (.inr v)
  let R := C.upper Q
  let ρ : Representation ℂ Mv (R.V v) := (R.ρ v).comp d.symm.toMonoidHom
  have hρA : IsAdmissible ρ := isAdmissible_comp_continuousMulEquiv (R.ρ v) d.symm (R.admissible v)
  have hρI : ρ.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff (R.ρ v) d.symm).mpr (R.irreducible v)
  let E : Representation.Equiv (ρ.comp d.toMonoidHom) (R.ρ v) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => by
      ext x
      change R.ρ v (d.symm (d g)) x = R.ρ v g x
      rw [d.symm_apply_apply]
  have hd (x : PlaceGroupPoints K W (.inr v)) : d (θ v x) = entrywiseAut (αv) n (d x) :=
    localPointsEquiv_twist K L σ n (.inr v) x
  let mE := finiteWeilProductHaar K L n v
  let mK := finiteIntegralHaar K n v
  let : mE.IsHaarMeasure := finiteWeilProductHaar_isHaar K L n v
  let : mK.IsHaarMeasure := finiteIntegralHaar_isHaar K n v
  obtain ⟨B, hB⟩ := localFactorTwistedTraceCoordinates d mE (R.ρ v) (R.admissible v)
    ρ hρA ⟨E⟩ (θ v).toMulEquiv (entrywiseAut (αv) n) hd ((C.twist Q).A v)
  obtain ⟨a, f, ha, hf, hm, ht⟩ :=
    exists_regularMatchedFiniteTensor_twistedDistribution_ne_zero K L n v σ l hNV hσ ρ hρA hρI B mK mE
  exact ⟨a, f, ha, hf, hm, fun hz => ht ((hB (finiteWeilProductTest K L n v a)).symm.trans hz)⟩

end TestDetection

end Langlands.TraceFormula

