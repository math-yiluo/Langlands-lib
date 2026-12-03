import Langlands.TraceFormula.CyclicScalarWeightsAtPlace
import Langlands.TraceFormula.CyclicScalarSplitPresentationTrace
import Langlands.TraceFormula.CyclicLiftMatchedFiniteTests
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftStatement
import Langlands.BaseChange.EllipticTraceRigidity
import Langlands.Representation.Character.ProportionalSeparation
import Langlands.Representation.Twist.AlgebraProof

/-! # Recovery of a local component at a split place -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Automorphic Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators
  Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uW


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance splitRecoveryBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance splitRecoveryBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance splitRecoveryMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitRecoveryMatrixBorel {R : Type*} [CommRing R]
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

private local instance splitRecoveryBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance splitRecoveryWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance splitRecoveryWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance splitRecoveryWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance splitRecoveryBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance splitRecoveryWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem splitRecoveryWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => splitRecoveryWeilCentral K L r

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r

private local instance splitRecoveryMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance splitRecoveryMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance splitRecoveryBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance splitRecoveryBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance splitRecoveryWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv Ev n)

private local instance splitRecoveryWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance splitRecoveryBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance splitRecoveryWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞F" => infiniteAdelicProductHaar K n mF
set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞F" => (m∞F).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance splitRecoveryBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance splitRecoveryWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section Insertion

attribute [local instance] Classical.decEq

variable [CompactSpace (AdeleQuotient L)]
  (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (m : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ (m + 1) mF mL)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n)


private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) :
    AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (k : ℕ) :
    AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] {k : ℕ}
    {p : Langlands.Global.FinitePlace F} (R : LocalRealization F k p) : AddCommGroup R.Space :=
  Submodule.addCommGroup _

set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (s : Finset Vf) (p : s) (Q₀ : D.ordinary) (Q : Fixed)
  (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} R)
  (Φ : R.Space →ₗ[ℂ] SE) (Λ : LocalRealization K n p.1)

private local instance : T2Space (FiniteLocalGL K n p.1) :=
  (FiniteAdelicGL.localGL_flathTopology p.1 r).1
private local instance : LocallyCompactSpace (FiniteLocalGL K n p.1) :=
  (FiniteAdelicGL.localGL_flathTopology p.1 r).2.1
private local instance : TotallyDisconnectedSpace (FiniteLocalGL K n p.1) :=
  (FiniteAdelicGL.localGL_flathTopology p.1 r).2.2.1

set_option hygiene false in
local notation "Arrays" => CyclicMatchedFiniteTests K L r σ (m + 1) H s
set_option hygiene false in
local notation "wF" => fun T : Arrays => cyclicScalarLowerWeight K L r σ mF mL D C (m + 1) A hUF hbF H s T Q₀
set_option hygiene false in
local notation "wE" => fun T : Arrays => cyclicScalarUpperWeight K L r σ mF mL D C (m + 1) A hUE hbE H s T Q

/-- The selected upper component is identified at a split place by varying its local test.
The reference array has nonzero lower weight, and its elliptic place can be varied when the
lower component there is supercuspidal. -/
def CyclicScalarSplitComponentRecoveryStatement : Prop :=
  (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val → R.isoClass.IsGaloisStable σ →
  (∀ w : FinitePlacesAbove (K := K) L p.1, (P.localComponent w.1).IsIrreducible) →
  (∀ w : FinitePlacesAbove (K := K) L p.1, (P.localComponent w.1).IsAdmissible) →
  (∀ a : Vf, H.base (.inr a) = finiteIntegralHaar K n a ∧
    H.upper (.inr a) = finiteWeilProductHaar K L n a) →
  IsCyclicShiftSplit K L (p.1.adicCompletion K) σ (m + 1) →
  Λ.IsIrreducible → ∀ hΛ : Λ.IsAdmissible,
  (∀ f : SchwartzBruhat (FiniteLocalGL K n p.1),
    Character.distribution (μF p.1) ((C.lower Q₀).ρ p.1) ((C.lower Q₀).admissible p.1)
        (baseSpectralFiniteTest K n p.1 f) =
      Character.distribution (finiteIntegralHaar K n p.1) Λ.representation hΛ f) →
  ∀ (k : ℂ), k ≠ 0 →
    (∀ T : Arrays, (∀ a : s, CyclicNormSupported K L r a.1 (T.lower a)) → (wE) T = k * (wF) T) →
    ∀ (T₀ : Arrays) (cusp : FinitePlacesAbove (K := K) L T₀.lowerCuspidalPlace.1),
      T₀.upperCuspidalPlace = finitePreimagePlace K L s T₀.lowerCuspidalPlace cusp →
      p ≠ T₀.lowerCuspidalPlace → (p = T₀.ellipticPlace → Λ.IsSupercuspidal) →
      (∀ a : s, CyclicNormSupported K L r a.1 (T₀.lower a)) → (wF) T₀ ≠ 0 →
      ∀ w : FinitePlacesAbove (K := K) L p.1,
        Nonempty ((completionPlaceAboveRepresentation p.1 w
          (P.localComponent w.1).representation).Equiv Λ.representation)

set_option maxHeartbeats 26000000 in
/-- Factor the two weights with the other local pairs fixed, then apply proportional trace
separation or elliptic trace rigidity on the full determinant group. -/
theorem cyclicScalarSplitComponentRecovery :
    CyclicScalarSplitComponentRecoveryStatement K L r σ mF mL D C m A hUF hUE hbF hbE H
      s p Q₀ Q R P Φ Λ := by
  classical
  intro hΦ hRange hStable hIP hAP hH hSplit hI hAd hTrace k hk hWeight T₀ cusp hCusp hp hSuper hN₀ hW₀ w
  let ν := finiteIntegralHaar K n p.1
  let : ν.IsHaarMeasure := finiteIntegralHaar_isHaar K n p.1
  obtain ⟨X⟩ := nonempty_cyclicSplitFiniteCoordinates K L p.1 σ m hSplit
  obtain ⟨hA, hIr, a, ha, hT⟩ := cyclicScalarSplitPresentationTrace K L r σ mF mL D C Q R P Φ
    p.1 m X w hΦ hRange hStable hIP hAP
  let F : ∀ b : {b : s // b ≠ p}, CyclicFiniteTestPair K L r σ (m + 1) H b.1.1 :=
    fun b => T₀.localPair b.1
  let eF := cyclicScalarLowerAwayWeight K L r σ mF mL D C (m + 1) A hUF hbF H s p F Q₀
  let eE := cyclicScalarUpperAwayWeight K L r σ mF mL D C (m + 1) A hUE hbE H s p F Q
  have hAt := cyclicScalarWeightsAtPlace K L r σ mF mL D C (m + 1) A hUF hUE hbF hbE H s p F
  have hF₀ := (hAt T₀ (fun _ => rfl)).2 Q₀
  have hE₀ := (hAt T₀ (fun _ => rfl)).1 Q
  change (wF) T₀ = eF * _ at hF₀
  change (wE) T₀ = eE * _ at hE₀
  have heF : eF ≠ 0 := by
    intro h
    apply hW₀
    rw [hF₀, h, zero_mul]
  have heE : eE ≠ 0 := by
    intro h
    apply mul_ne_zero hk hW₀
    rw [← hWeight T₀ hN₀, hE₀, h, zero_mul]
  let π := splitPlaceComponent p.1 P w
  let trU := fun f : SchwartzBruhat (FiniteLocalGL K n p.1) => Character.distribution ν π hA f
  let trF := fun f : SchwartzBruhat (FiniteLocalGL K n p.1) => Character.distribution ν Λ.representation hAd f
  have hLocal (f : SchwartzBruhat (FiniteLocalGL K n p.1))
      (hf : p = T₀.ellipticPlace → IsEllipticSupported (f : FiniteLocalGL K n p.1 → ℂ)) :
      (eE * a) * trU f = (k * eF) * trF f := by
    obtain ⟨M⟩ := nonempty_cyclicSplitFiniteTest K L p.1 σ m n X f
    obtain ⟨T, hTp, hRest, hN⟩ := exists_cyclicLiftMatchedFiniteTests_replace_split
      K L r σ m H s hH T₀ cusp hCusp p hp X M hf hN₀
    have hl := (hAt T hRest).2 Q₀
    have hu := (hAt T hRest).1 Q
    rw [hTp] at hl hu
    change (wF) T = eF * Character.distribution (μF p.1) ((C.lower Q₀).ρ p.1)
      ((C.lower Q₀).admissible p.1) (baseSpectralFiniteTest K n p.1 f) at hl
    rw [hTrace] at hl
    change (wF) T = eF * trF f at hl
    change (wE) T = eE * twistedDistribution (μE p.1) ((C.upper Q).ρ p.1)
      ((C.upper Q).admissible p.1) ((C.twist Q).A p.1).toLinearMap
      (weilSpectralFiniteTest K L r p.1 (finiteWeilProductTest K L n p.1 M.upper)) at hu
    rw [hT f M] at hu
    change (wE) T = eE * (a * trU f) at hu
    rw [mul_assoc, mul_assoc, ← hu, ← hl]
    exact hWeight T hN
  change Nonempty (π.Equiv Λ.representation)
  by_cases hpE : p = T₀.ellipticPlace
  · let : ValuativeRel (p.1.adicCompletion K) := FiniteCompletion.valuativeRel p.1
    let : IsNonarchimedeanLocalField (p.1.adicCompletion K) := FiniteCompletion.isNonarchimedeanLocalField p.1
    let : CharZero (p.1.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (p.1.adicCompletion K)).injective
    have hSC := (LocalRealization.isSupercuspidal_iff_representation Λ).mp (hSuper hpE)
    let c := (k * eF) / (eE * a)
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hk heF) (mul_ne_zero heE ha)
    have hd (f : SchwartzBruhat (FiniteLocalGL K n p.1))
        (hf : IsEllipticSupported (f : FiniteLocalGL K n p.1 → ℂ)) : trU f = c * trF f := by
      calc trU f = ((eE * a) * trU f) / (eE * a) := by
              rw [mul_comm (eE * a), mul_div_cancel_right₀ _ (mul_ne_zero heE ha)]
        _ = c * trF f := by rw [hLocal f (fun _ => hf), mul_div_right_comm]
    obtain ⟨χ, hχ, hIso⟩ := ellipticTraceRigidity (p.1.adicCompletion K) n ⊤ isOpen_univ
      inferInstance π hA Λ.representation hSC.2 hIr hI c hc ν (fun f hf _ => hd f hf)
    have hχ1 : χ = 1 := MonoidHom.ext fun x => hχ x (Subgroup.mem_top x)
    rw [hχ1, MonoidHom.one_comp, Langlands.twist_one] at hIso
    exact hIso
  · exact CharacterSeparation.nonempty_equiv_of_distribution_proportional ν hA hAd hIr hI
      (mul_ne_zero hk heF) (fun f => hLocal f (fun h => (hpE h).elim))

end Insertion
end Langlands.TraceFormula
