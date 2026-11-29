import Langlands.TraceFormula.CyclicScalarPresentationFactors
import Langlands.TraceFormula.MatchedFiniteTestInsertion
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction

/-! # The auxiliary detecting tests of a fixed Weil cuspidal summand -/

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

private local instance scalarAuxiliaryBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance scalarAuxiliaryBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance scalarAuxiliaryMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance scalarAuxiliaryMatrixBorel {R : Type*} [CommRing R]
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

private local instance scalarAuxiliaryBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance scalarAuxiliaryWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance scalarAuxiliaryWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance scalarAuxiliaryWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance scalarAuxiliaryBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance scalarAuxiliaryWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem scalarAuxiliaryWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => scalarAuxiliaryWeilCentral K L r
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
private local instance scalarAuxiliaryUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance scalarAuxiliaryUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance scalarAuxiliaryUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance scalarAuxiliaryWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n)
private local instance scalarAuxiliaryWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] := localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace
private local instance scalarAuxiliaryWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance scalarAuxiliaryWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance scalarAuxiliaryRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance scalarAuxiliaryContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance scalarAuxiliarySmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance scalarAuxiliaryFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance scalarAuxiliaryRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance scalarAuxiliaryLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

variable (l : ℕ) (H : CyclicLocalHaarData K L n) (s : Finset Vf) (v aux : s)

set_option hygiene false in
local notation "Off" => {p : s // p ≠ v}
set_option hygiene false in
local notation "Pair" => CyclicFiniteTestPair K L r σ l H

section Assemble

variable (haux : aux ≠ v) (q : FinitePlacesAbove L aux.1)
  (F : ∀ p : Off, Pair p.1.1) (B : Pair v.1)

set_option maxHeartbeats 9500000 in
/-- Keep the auxiliary cusp pair and all other chosen finite pairs while
inserting an arbitrary elliptic pair at the distinguished place. -/
theorem exists_matchedFiniteTests_insert_elliptic
    (hF : HasVanishingConstantTerms ((F ⟨aux, haux⟩).lower : FiniteLocalGL K n aux.1 → ℂ))
    (hE : HasVanishingConstantTerms ((F ⟨aux, haux⟩).upper q : FiniteLocalGL L n q.1 → ℂ))
    (hbF : IsEllipticSupported (F := Fv[v.1]) B.lower)
    (hbE : IsSigmaEllipticSupported (localGalois K L σ (.inr v.1)) l
      (finiteWeilProductTest K L n v.1 B.upper)) :
    ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
      P.ellipticPlace = v ∧ P.lowerCuspidalPlace = aux ∧
      P.upperCuspidalPlace = finitePreimagePlace K L s aux q ∧
      P.localPair v = B ∧ ∀ p : Off, P.localPair p.1 = F p := by
  classical
  let M (p : s) : Pair p.1 := if h : p = v then h.symm ▸ B else F ⟨p, h⟩
  have hv : M v = B := by simp [M]
  have hoff (p : Off) : M p.1 = F p := by simp [M, p.2]
  obtain ⟨P, hv', haux', hq', hP⟩ := exists_matchedFiniteTests_of_localPairs M v aux q
    (by rw [hv]; exact hbF) (by rw [hv]; exact hbE)
    (by rw [hoff ⟨aux, haux⟩]; exact hF) (by rw [hoff ⟨aux, haux⟩]; exact hE)
  exact ⟨P, hv', haux', hq', (hP v).trans hv, fun p => (hP p.1).trans (hoff p)⟩

end Assemble

section Nonvanishing

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (U : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uW} U) (Φ : U.Space →ₗ[ℂ] SE)
  (haux : aux ≠ v) (q : FinitePlacesAbove L aux.1)

set_option hygiene false in
local notation "τ" => C.upper Q
set_option hygiene false in
local notation "T" => C.twist Q

/-- The finite tests away from the distinguished elliptic place can be fixed
with nonzero upper factors and with both auxiliary cusp conditions. -/
def CyclicScalarAuxiliaryTestsStatement : Prop :=
  TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u} →
  TwistedTraceRegularNonvanishingStatement.{u, u, u} →
  IsCyclicAlgebra σ l →
  (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
    H.upper (.inr p) = finiteWeilProductHaar K L n p) →
  (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  (∀ q' : FinitePlacesAbove L aux.1, q' = q) →
  (P.localComponent q.1).IsSupercuspidal →
  ∃ F : ∀ p : Off, Pair p.1.1,
    HasVanishingConstantTerms ((F ⟨aux, haux⟩).lower : FiniteLocalGL K n aux.1 → ℂ) ∧
    HasVanishingConstantTerms ((F ⟨aux, haux⟩).upper q : FiniteLocalGL L n q.1 → ℂ) ∧
    ∀ p : Off,
      let w := p.1.1
      let φ := finiteWeilProductTest K L n w (F p).upper
      twistedDistribution (μE w) ((τ).ρ w) ((τ).admissible w) ((T).A w).toLinearMap
        (weilSpectralFiniteTest K L r w φ) ≠ 0

set_option maxHeartbeats 12800000 in
theorem cyclicScalarAuxiliaryTests :
    CyclicScalarAuxiliaryTestsStatement K L r σ mF mL D C l H s v aux Q U P Φ haux q := by
  classical
  intro hCusp hNV hσ hH hΦ hRange hq hSC
  let RF := finiteIntegralHaar K n
  let RE := finiteWeilProductHaar K L n
  have hpair (p : Vf) (a : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.1))
      (f : SchwartzBruhat (FiniteLocalGL K n p))
      (hm : AreConcordant (F := Fv[p]) (localGalois K L σ (.inr p)) l (RF p) (RE p)
        (finiteWeilProductTest K L n p a) f) :
      AreConcordant (F := Fv[p]) (localGalois K L σ (.inr p)) l (H.base (.inr p)) (H.upper (.inr p))
        (finiteWeilProductTest K L n p a) f := by
    rw [(hH p).1, (hH p).2]
    exact hm
  have hρ := ((P.localComponent q.1).isSupercuspidal_iff_representation).mp hSC
  obtain ⟨hτ, A, hA⟩ :=
    cyclicScalarUpperPresentationFactor K L r σ mF mL D C Q U P Φ aux.1 q hq
      hΦ hRange hρ.1 hρ.2.1
  let : (RF aux.1).IsHaarMeasure := finiteIntegralHaar_isHaar K n aux.1
  let : (RE aux.1).IsHaarMeasure := finiteWeilProductHaar_isHaar K L n aux.1
  obtain ⟨_, a₀, f₀, hCuspE, hCuspF, hm, hne⟩ := auxiliaryCuspFormTensor K L n aux.1 σ l
    hCusp hσ (Nat.succ_pos r) q hq (P.localComponent q.1).representation hρ.2 hρ.1
    A (RF aux.1) (RE aux.1)
  let B₀ : Pair aux.1 := ⟨f₀, a₀, hpair aux.1 a₀ f₀ hm⟩
  have hex (p : Off) := exists_cyclicScalarUpperRegularFiniteTest K L r σ mF mL D C Q l p.1.1 hNV hσ
  choose a f _ _ hm' hn' using hex
  let B (p : Off) : Pair p.1.1 :=
    if h : p.1 = aux then h.symm ▸ B₀ else ⟨f p, a p, hpair p.1.1 (a p) (f p) (hm' p)⟩
  have hB₀ : B ⟨aux, haux⟩ = B₀ := by simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hB₀]
    exact hCuspF
  · rw [hB₀]
    exact hCuspE
  · intro p
    by_cases hp : p.1 = aux
    · have heq : p = ⟨aux, haux⟩ := Subtype.ext hp
      subst p
      simp only [hB₀]
      exact fun hz => hne ((hA (finiteWeilProductTest K L n aux.1 a₀)).symm.trans hz)
    · simpa only [B, dite_eq_right hp] using hn' p

end Nonvanishing

end Langlands.TraceFormula
