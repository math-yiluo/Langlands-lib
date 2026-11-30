import Langlands.TraceFormula.CyclicScalarPresentationFactors
import Langlands.TraceFormula.CyclicScalarUpperGroupedPresentationFactor
import Langlands.TraceFormula.MatchedFiniteTestInsertion
import Langlands.TraceFormula.SplitPlaceCyclicTestPairs

/-! # Auxiliary detecting tests of a fixed Weil cuspidal summand at two split places

At two distinct split places `v₁` and `v₂` of a finite level, a cusp-form pair at `v₁` and an
elliptic pair at `v₂`, together with regular pairs at the other places, have nonzero upper
twisted factors; any pair at a further place `v` can then be inserted.
-/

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
open scoped CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uW
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance splitAuxiliaryBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance splitAuxiliaryBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance splitAuxiliaryMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitAuxiliaryMatrixBorel {R : Type*} [CommRing R]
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

private local instance splitAuxiliaryBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance splitAuxiliaryWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance splitAuxiliaryWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance splitAuxiliaryWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance splitAuxiliaryBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance splitAuxiliaryWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem splitAuxiliaryWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => splitAuxiliaryWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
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
private local instance splitAuxiliaryUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance splitAuxiliaryUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance splitAuxiliaryUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance splitAuxiliaryWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n)
private local instance splitAuxiliaryWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] := localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace
private local instance splitAuxiliaryWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v
private local instance splitAuxiliaryUpperMatrixT2 (v : Vf) :
    T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance splitAuxiliaryUpperMatrixLC (v : Vf) :
    LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance splitAuxiliaryUpperMatrixTD (v : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n
private local instance splitAuxiliaryUpperHaar (v : Vf) :
    (finiteWeilProductHaar K L n v).IsHaarMeasure :=
  finiteWeilProductHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance splitAuxiliaryWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance splitAuxiliaryRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance splitAuxiliaryContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance splitAuxiliarySmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance splitAuxiliaryFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance splitAuxiliaryRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance splitAuxiliaryLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

variable (l : ℕ) (H : CyclicLocalHaarData K L n) (s : Finset Vf) (v v₁ v₂ : s)

set_option hygiene false in
local notation "Off" => {p : s // p ≠ v}
set_option hygiene false in
local notation "Pair" => CyclicFiniteTestPair K L r σ l H

section Assemble

variable (h₁ : v₁ ≠ v) (h₂ : v₂ ≠ v) (q : FinitePlacesAbove L v₁.1)
  (F : ∀ p : Off, Pair p.1.1) (B : Pair v.1)

set_option maxHeartbeats 9500000 in
/-- Keep chosen pairs away from `v`, with a cusp-form pair at `v₁` and an elliptic pair at
`v₂`, while inserting an arbitrary pair at `v`. -/
theorem exists_matchedFiniteTests_insert_split
    (hF : HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).lower : FiniteLocalGL K n v₁.1 → ℂ))
    (hE : HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).upper q : FiniteLocalGL L n q.1 → ℂ))
    (heF : IsEllipticSupported (F := Fv[v₂.1]) (F ⟨v₂, h₂⟩).lower)
    (heE : IsSigmaEllipticSupported (localGalois K L σ (.inr v₂.1)) l
      (finiteWeilProductTest K L n v₂.1 (F ⟨v₂, h₂⟩).upper)) :
    ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
      P.ellipticPlace = v₂ ∧ P.lowerCuspidalPlace = v₁ ∧
      P.upperCuspidalPlace = finitePreimagePlace K L s v₁ q ∧
      P.localPair v = B ∧ ∀ p : Off, P.localPair p.1 = F p := by
  classical
  let M (p : s) : Pair p.1 := if h : p = v then h.symm ▸ B else F ⟨p, h⟩
  have hv : M v = B := by simp [M]
  have hoff (p : Off) : M p.1 = F p := by simp [M, p.2]
  obtain ⟨P, hv', haux', hq', hP⟩ := exists_matchedFiniteTests_of_localPairs M v₂ v₁ q
    (by rw [hoff ⟨v₂, h₂⟩]; exact heF) (by rw [hoff ⟨v₂, h₂⟩]; exact heE)
    (by rw [hoff ⟨v₁, h₁⟩]; exact hF) (by rw [hoff ⟨v₁, h₁⟩]; exact hE)
  exact ⟨P, hv', haux', hq', (hP v).trans hv, fun p => (hP p.1).trans (hoff p)⟩

end Assemble

section Nonvanishing

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (U : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uW} U) (Φ : U.Space →ₗ[ℂ] SE)
  (h₁ : v₁ ≠ v) (h₂ : v₂ ≠ v)

set_option hygiene false in
local notation "τ" => C.upper Q
set_option hygiene false in
local notation "T" => C.twist Q

/-- At two distinct split places `v₁`, `v₂` of the level, different from `v`, at which the
presented components are supercuspidal, the finite tests away from `v` can be fixed with a
cusp-form pair at `v₁`, an elliptic pair at `v₂`, and nonzero upper twisted factors at
every place of the level other than `v`. -/
def CyclicScalarSplitAuxiliaryTestsStatement : Prop :=
  SplitTensorTwistedTraceStatement.{u, u} →
  TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u} →
  TwistedTraceRegularNonvanishingStatement.{u, u, u} →
  IsCyclicAlgebra σ l →
  (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
    H.upper (.inr p) = finiteWeilProductHaar K L n p) →
  (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  U.isoClass.IsGaloisStable σ →
  v₁ ≠ v₂ →
  IsCyclicShiftSplit K L Fv[v₁.1] σ l →
  IsCyclicShiftSplit K L Fv[v₂.1] σ l →
  (∀ w : FinitePlacesAbove L v₁.1, (P.localComponent w.1).IsSupercuspidal) →
  (∀ w : FinitePlacesAbove L v₂.1, (P.localComponent w.1).IsSupercuspidal) →
  ∃ (q : FinitePlacesAbove L v₁.1) (F : ∀ p : Off, Pair p.1.1),
    HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).lower : FiniteLocalGL K n v₁.1 → ℂ) ∧
    HasVanishingConstantTerms ((F ⟨v₁, h₁⟩).upper q : FiniteLocalGL L n q.1 → ℂ) ∧
    IsEllipticSupported (F := Fv[v₂.1]) ((F ⟨v₂, h₂⟩).lower : FiniteLocalGL K n v₂.1 → ℂ) ∧
    IsSigmaEllipticSupported (localGalois K L σ (.inr v₂.1)) l
      (finiteWeilProductTest K L n v₂.1 (F ⟨v₂, h₂⟩).upper) ∧
    ∀ p : Off,
      let w := p.1.1
      let φ := finiteWeilProductTest K L n w (F p).upper
      twistedDistribution (μE w) ((τ).ρ w) ((τ).admissible w) ((T).A w).toLinearMap
        (weilSpectralFiniteTest K L r w φ) ≠ 0

set_option maxHeartbeats 12800000 in
theorem cyclicScalarSplitAuxiliaryTests :
    CyclicScalarSplitAuxiliaryTestsStatement K L r σ mF mL D C l H s v v₁ v₂ Q U P Φ h₁ h₂ := by
  classical
  intro hT hEll hNV hσ hH hΦ hRange hst h12 hs₁ hs₂ hsc₁ hsc₂
  have hpair (p : Vf) (a : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.1))
      (f : SchwartzBruhat (FiniteLocalGL K n p))
      (hm : AreConcordant (F := Fv[p]) (localGalois K L σ (.inr p)) l (finiteIntegralHaar K n p)
        (finiteWeilProductHaar K L n p) (finiteWeilProductTest K L n p a) f) :
      AreConcordant (F := Fv[p]) (localGalois K L σ (.inr p)) l (H.base (.inr p))
        (H.upper (.inr p)) (finiteWeilProductTest K L n p a) f := by
    rw [(hH p).1, (hH p).2]
    exact hm
  have hA₁ := splitPlaceCyclicTestPairs.{u, uW} K L r σ l H v₁.1 U P hT hσ hs₁ hst hsc₁
    (hH v₁.1).1 (hH v₁.1).2
  have hA₂ := splitPlaceCyclicTestPairs.{u, uW} K L r σ l H v₂.1 U P hT hσ hs₂ hst hsc₂
    (hH v₂.1).1 (hH v₂.1).2
  obtain ⟨q, B₁, hB₁F, hB₁E, hB₁⟩ := hA₁.1
  obtain ⟨B₂, hB₂F, hB₂E, hB₂⟩ := hA₂.2 hEll
  obtain ⟨hτ₁, A₁, hG₁⟩ := cyclicScalarUpperGroupedPresentationFactor.{u, uW} K L r σ mF mL D C
    Q U P Φ v₁.1 hΦ hRange (fun w => (hsc₁ w).1) (fun w => (hsc₁ w).2.1)
  obtain ⟨hτ₂, A₂, hG₂⟩ := cyclicScalarUpperGroupedPresentationFactor.{u, uW} K L r σ mF mL D C
    Q U P Φ v₂.1 hΦ hRange (fun w => (hsc₂ w).1) (fun w => (hsc₂ w).2.1)
  have hne₁ : twistedDistribution (μE v₁.1) ((τ).ρ v₁.1) ((τ).admissible v₁.1)
      ((T).A v₁.1).toLinearMap
      (weilSpectralFiniteTest K L r v₁.1 (finiteWeilProductTest K L n v₁.1 B₁.upper)) ≠ 0 :=
    fun hz => hB₁ hτ₁ A₁ ((hG₁ _).symm.trans hz)
  have hne₂ : twistedDistribution (μE v₂.1) ((τ).ρ v₂.1) ((τ).admissible v₂.1)
      ((T).A v₂.1).toLinearMap
      (weilSpectralFiniteTest K L r v₂.1 (finiteWeilProductTest K L n v₂.1 B₂.upper)) ≠ 0 :=
    fun hz => hB₂ hτ₂ A₂ ((hG₂ _).symm.trans hz)
  have hex (p : Off) :=
    exists_cyclicScalarUpperRegularFiniteTest K L r σ mF mL D C Q l p.1.1 hNV hσ
  choose a f _ _ hm' hn' using hex
  let B (p : Off) : Pair p.1.1 :=
    if h : p.1 = v₁ then h.symm ▸ B₁ else if h' : p.1 = v₂ then h'.symm ▸ B₂
      else ⟨f p, a p, hpair p.1.1 (a p) (f p) (hm' p)⟩
  have h21 : v₂ ≠ v₁ := fun h => h12 h.symm
  have hB₁' : B ⟨v₁, h₁⟩ = B₁ := by simp [B]
  have hB₂' : B ⟨v₂, h₂⟩ = B₂ := by simp [B, h21]
  refine ⟨q, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB₁']
    exact hB₁F
  · rw [hB₁']
    exact hB₁E
  · rw [hB₂']
    exact hB₂F
  · rw [hB₂']
    exact hB₂E
  · intro p
    by_cases hp₁ : p.1 = v₁
    · have heq : p = ⟨v₁, h₁⟩ := Subtype.ext hp₁
      subst heq
      simp only [hB₁']
      exact hne₁
    · by_cases hp₂ : p.1 = v₂
      · have heq : p = ⟨v₂, h₂⟩ := Subtype.ext hp₂
        subst heq
        simp only [hB₂']
        exact hne₂
      · simpa only [B, dite_eq_right hp₁, dite_eq_right hp₂] using hn' p

end Nonvanishing

end Langlands.TraceFormula
