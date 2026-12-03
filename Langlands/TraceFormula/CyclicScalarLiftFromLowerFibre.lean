import Langlands.TraceFormula.CyclicScalarLowerFibreComparison
import Langlands.TraceFormula.CyclicScalarLowerFibreWeights
import Langlands.TraceFormula.CyclicScalarSummandCharacterData
import Langlands.TraceFormula.CyclicScalarUpperTwistedSatakeLabel
import Langlands.TraceFormula.WeilFixedSummandGaloisStability
import Langlands.BaseChange.UnramifiedBaseChangeHom
import Langlands.BaseChange.FundamentalLemma
import Langlands.TraceFormula.CyclicScalarFactoredSpectralComparisonAtLevel
import Langlands.TraceFormula.CyclicScalarLowerSummandSelection
import Langlands.TraceFormula.CyclicScalarLowerArchimedeanPositivity
import Langlands.TraceFormula.CyclicScalarAssemblyPremises
import Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonProof
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof

/-! # Cuspidal lifts from the lower spherical fibre

A matched finite test with norm-determinant support and a nonzero ordinary factor
at a selected cusp detects a weak base change in the fixed Weil spectrum, provided
the archimedean factors are nonnegative and detect the selected cusp. See the
paired Markdown.
-/

noncomputable section

open Langlands.Automorphic
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

universe u uV uW

open GlobalizationTensor WeilGeneralLinearCuspidalTransport


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance lowerFibreLiftBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerFibreLiftBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerFibreLiftMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerFibreLiftMatrixBorel {R : Type*} [CommRing R]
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

private local instance lowerFibreLiftBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerFibreLiftWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerFibreLiftWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerFibreLiftWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerFibreLiftBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerFibreLiftWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerFibreLiftWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerFibreLiftWeilCentral K L r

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

private local instance lowerFibreLiftMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerFibreLiftMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerFibreLiftArchimedeanLC (F : Type u) [Field F] [NumberField F] (k : ℕ)
    (a : InfinitePlace F) : LocallyCompactSpace (GeneralLinear k a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → a.Completion))
  infer_instance

private local instance lowerFibreLiftBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerFibreLiftBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerFibreLiftWeilLC (v : Vf) :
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

private local instance lowerFibreLiftWeilTD (v : Vf) :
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

private local instance lowerFibreLiftBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerFibreLiftWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance lowerFibreLiftBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerFibreLiftWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)
  (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
  (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

variable (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
  (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E)
  (H : CyclicLocalHaarData K L n) (s : Finset Vf) (c : ℝ)

set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f

local instance lowerFibreLiftRationalGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F m) := Submodule.addCommGroup _
local instance lowerFibreLiftContinuousGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F m) := Submodule.addCommGroup _
local instance lowerFibreLiftSmoothGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
local instance lowerFibreLiftFormsGroup (F : Type u) [Field F] [NumberField F] (m : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F m) := Submodule.addCommGroup _
local instance lowerFibreLiftLocalGroup {F : Type u} [Field F] [NumberField F] {m : ℕ}
    {v : Langlands.Global.FinitePlace F} (A : Langlands.Automorphic.LocalRealization F m v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

local instance lowerFibreLiftValuativeRel (v : Vf) : ValuativeRel (v.adicCompletion K) :=
  (CompletionPadic.topologicalData v).valuativeRel
local instance lowerFibreLiftLocalField (v : Vf) :
    IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
local instance lowerFibreLiftLocalT2 (v : Vf) : T2Space (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) n
local instance lowerFibreLiftLocalLC (v : Vf) : LocallyCompactSpace (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n
local instance lowerFibreLiftLocalTD (v : Vf) : TotallyDisconnectedSpace (FiniteLocalGL K n v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n

open Langlands.Correspondence
open scoped Langlands.TraceFormula.PlaceCompletion

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "SU" => cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s
set_option hygiene false in
local notation "archTrace[" Q "]" =>
  operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
    (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

set_option maxHeartbeats 9000000 in
omit [CompactSpace (AdeleQuotient K)] in
/-- A fixed upper summand admits a unitary cuspidal presentation with the summand's
upper twisted spherical labels at almost all places. -/
private theorem unitaryPresentation_of_fixedSummand (Q : Fixed) :
    ∃ (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      HasUnitaryCentralCharacter T ∧
      ∀ᶠ p : Vf in Filter.cofinite,
        ∃ (hv : ∀ q : FinitePlacesAbove L p, q.1 ∉ P.spectralSystem.exceptional),
          ∀ (χ : ∀ q : FinitePlacesAbove L p,
              SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ),
            IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p χ →
            ∀ q : FinitePlacesAbove L p,
              IsSatakeCharacter (towerPadicField p q.1) r
                (P.spectralSystem.eigenvalues q.1 (hv q)) (χ q) := by
  obtain ⟨T, Ψ, hΨ, hcl⟩ := cyclicScalarUpperSummandRealization K L r σ D Q
  have hT := weilCuspidalRealization_hasUnitaryCentralCharacter K L r parabolicDynamic
    hGE Z zE hiE PUnit zIso hcE T Ψ hΨ
  obtain ⟨B, hBI, hBA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r T
  obtain ⟨P₁, hP₁⟩ := T.exists_presentation_of_finiteSlice B hBI hBA
  obtain ⟨P, _⟩ := CuspidalSpectralPresentation.exists_small.{u, u, uW} P₁ hP₁
  exact ⟨T, P, hT, cyclicScalarUpperTwistedSatakeLabel K L r σ mF mL D C Q T P Ψ hΨ
    (hcl ▸ Submodule.le_topologicalClosure _)⟩

/-- A nonzero lower factor for matched finite tests supported on norm determinants gives a
unitary cuspidal weak lift. The spectral comparison must hold with the same positive constant
at every level containing `s`. The lower archimedean factors are nonnegative, with a nonzero
factor at the selected summand `Q₀`. The local traces of the supplied presentation `P₀` agree
with the finite traces of `Q₀`. -/
def CyclicScalarLiftFromLowerFibreStatement : Prop :=
  FundamentalLemmaStatement.{u, u} → IsCyclicAlgebra σ l →
  CyclicFiniteHaarNormalization K L r H → 0 < c →
  (∀ p : Vf, p ∉ s → ∀ q : FinitePlacesAbove L p, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  (∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    ∃ X Y : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) X ∧
      HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) Y ∧ Y = (c : ℂ) * X) →
  (∀ Q : D.ordinary, ∃ y : ℝ, 0 ≤ y ∧ archTrace[Q] = y) →
  ∀ (P : CyclicMatchedFiniteTests K L r σ l H s) (Q₀ : D.ordinary)
    (S : CuspidalOperatorRealization K r) (P₀ : CuspidalSpectralPresentation.{u, uV} S),
    (C.lower Q₀).exceptional ⊆ s → archTrace[Q₀] ≠ 0 →
    cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H s P Q₀ ≠ 0 →
    (∀ p : s, ∀ g : FiniteLocalGL K n p.1, P.lower p g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.1.adicCompletion K) :
        (p.1.adicCompletion K ⊗[K] L) →* p.1.adicCompletion K)).range) →
    ∀ (hadm : ∀ p : Vf, IsAdmissible (P₀.localComponent p).representation),
    (∀ (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)),
      DF[Q₀] p (baseSpectralFiniteTest K n p f) =
        Character.distribution (finiteIntegralHaar K n p) (P₀.localComponent p).representation
          (hadm p) f) →
    ∃ T : CuspidalOperatorRealization L r, HasUnitaryCentralCharacter T ∧
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW} T.isoClass S.isoClass

include hbE in
set_option maxHeartbeats 24000000 in
/-- Separate the lower fibre and use the nonzero sum of its weights. One upper summand on the
same fibre exists, and the spherical characters of its presentation give the residue-degree
power identities. -/
theorem cyclicScalarLiftFromLowerFibre :
    CyclicScalarLiftFromLowerFibreStatement.{u, uV, uW} K L r σ mF mL D C l A hUF hUE
      hbF hbE H s c := by
  classical
  intro hFL hσ hvol hc hram hComp harch P Q₀ S P₀ hQ₀ harch₀ hfin hnorm hadm htrace₀
  have hbex (p : Tail) (q : FinitePlacesAbove L p.1) :
      ∃ b : SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ]
          SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
          (q.1.asIdeal.inertiaDeg (𝓞 K)) r b := by
    obtain ⟨b, hb⟩ := (unramifiedBaseChangeHom (CompletionPadic.residuePrime p.1)
      (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
      (q.1.asIdeal.inertiaDeg (𝓞 K)) r).exists
    exact ⟨b, hram p.1 p.2 q, hb⟩
  choose b hb using hbex
  obtain ⟨χU, χF, _, _, _, ⟨hχU, hU0, hχF, hF0, hUb, hFb, hUs, hFs⟩, _⟩ :=
    cyclicScalarSummandCharacterData.{u, uV} K L r σ mF mL D C hUF hUE s P.ellipticPlace
  let j₀ : SF := ⟨Q₀, fun p hp =>
    ne_of_eq_of_ne
      (lower_unitTrace_eq_one K L r σ mF mL D C hUF Q₀ p (fun h => hp (hQ₀ h)))
      one_ne_zero⟩
  let LowerFibre := {j : SF // ∀ p q, (χF j p).comp (b p q) = (χF j₀ p).comp (b p q)}
  let UpperFibre := {i : SU // ∀ p q, χU i p q = (χF j₀ p).comp (b p q)}
  let x₀ : LowerFibre := ⟨j₀, fun _ _ => rfl⟩
  have heq :
      (∑' i : UpperFibre, cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P i.1.1) =
      (c : ℂ) * ∑' j : LowerFibre, cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P j.1.1 :=
    cyclicScalarLowerFibreComparison K L r σ mF mL D C l A hUF hUE hbF hbE H s c hFL hσ
      hvol hComp b hb χU χF hχU hU0 hχF hF0 hUb hFb hUs hFs P j₀
  obtain ⟨_, _, hsum, _, _⟩ := hComp s (Finset.Subset.refl s) P
  obtain ⟨Sr, Pr, _, _, hloc, htrace, hsat⟩ :=
    cyclicScalarLowerSummandPresentations.{u, uV} K L r σ mF mL D C
  let e (j : LowerFibre) : D.ordinary := j.1.1
  have hsame (j : LowerFibre) :
      SpectralSystem.SameResidueDegreePowers L (Pr (e j)).spectralSystem
        (Pr (e x₀)).spectralSystem :=
    sameResidueDegreePowers_of_lowerFibre K L r σ mF mL D C hUF s
      Sr Pr hsat b hb χF hχF j.1 j₀ j.2
  have hsum' := hsum.summable.comp_injective (i := e)
    (Subtype.val_injective.comp Subtype.val_injective)
  have hnonzero :
      (∑' j : LowerFibre, cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s P j.1.1) ≠ 0 :=
    tsum_cyclicScalarLowerWeight_ne_zero K L r σ mF mL D C l A hUF hbF H hσ Sr Pr
      hloc htrace s P hram (fun p hp => hnorm ⟨p, hp⟩) e x₀ hsame hfin harch harch₀ hsum'
  have hupper :
      (∑' i : UpperFibre, cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s P i.1.1) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hnonzero
  have hex : Nonempty UpperFibre := by
    by_contra h
    let : IsEmpty UpperFibre := not_nonempty_iff.mp h
    exact hupper tsum_empty
  obtain ⟨i⟩ := hex
  obtain ⟨T, Pu, hT, hUSat⟩ :=
    unitaryPresentation_of_fixedSummand.{u, uW} K L r σ mF mL D C i.1.1
  refine ⟨T, hT, (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff T S).mpr
    ⟨P₀, Pu, ?_⟩⟩
  filter_upwards [hUSat, s.eventually_cofinite_notMem,
    P₀.spectralSystem.exceptional.eventually_cofinite_notMem] with p hUp hp hs
  obtain ⟨ht, hUp⟩ := hUp
  have hU := hUp (χU i.1 ⟨p, hp⟩) ⟨i.1.2 p hp, hχU i.1 ⟨p, hp⟩⟩
  obtain ⟨χ, hχ, -, hsc⟩ := cuspidalLocalSphericalCharacter.{u, uV} S P₀ p hs
  let unitTest := TestFunction.subgroupIndicator
    (FiniteAdelicGL.localIntegral K n p) (FiniteAdelicGL.isCompact_localIntegral K n p)
  have hRatio (x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
      DF[Q₀] p (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) =
        χ x * DF[Q₀] p (baseSpectralFiniteTest K n p unitTest) := by
    rw [htrace₀ p, htrace₀ p, ← twistedDistribution_one]
    exact ((hsc x).scaling (finiteIntegralHaar K n p) (finiteIntegralHaar_self K n p)
      (finiteSphericalTest p r x) unitTest (fun _ => rfl) (fun _ => rfl)).2 (hadm p) 1
  have hUnit : DF[Q₀] p (TestFunction.characteristic (UF p).isClopen (hUF p)) =
      DF[Q₀] p (baseSpectralFiniteTest K n p unitTest) := by
    rw [← baseSpectralSphericalTest_one K r p,
      baseSpectralSphericalTest_eq_baseSpectralFiniteTest K r p 1, hRatio 1, map_one, one_mul]
  have hF : χF j₀ ⟨p, hp⟩ = χ := AlgHom.ext fun x =>
    mul_left_cancel₀ (j₀.2 p hp) ((hχF j₀ ⟨p, hp⟩ x).symm.trans
      ((hRatio x).trans ((congrArg (χ x * ·) hUnit.symm).trans (mul_comm _ _))))
  refine ⟨hs, ht, fun q => (hb ⟨p, hp⟩ q).1, fun q => ?_⟩
  apply ((hb ⟨p, hp⟩ q).2.comp_satake_eq_iff hχ (hU q)).mp
  rw [← hF]
  exact (i.2 ⟨p, hp⟩ q).symm

section FiniteTestChoice

variable (S : CuspidalOperatorRealization K r) (P : CuspidalSpectralPresentation.{u, uV} S)
  (s₀ : Finset Vf)

/-- Every level containing `s₀` admits matched finite tests supported on norm determinants
whose lower local traces on `P` are all nonzero. The measures at the finite places are the
integral-subgroup normalizations. -/
def HasCyclicScalarDetectingFiniteTests : Prop :=
  ∀ (hadm : ∀ p : Vf, IsAdmissible (P.localComponent p).representation)
    (t : Finset Vf), s₀ ⊆ t → ∀ H : CyclicLocalHaarData K L n,
    (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L n p) →
    ∃ B : CyclicMatchedFiniteTests K L r σ l H t,
      (∀ p : t, ∀ g : FiniteLocalGL K n p.1, B.lower p g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm (p.1.adicCompletion K) :
          (p.1.adicCompletion K ⊗[K] L) →* p.1.adicCompletion K)).range) ∧
      ∀ p : t, Character.distribution (finiteIntegralHaar K n p.1)
        (P.localComponent p.1).representation (hadm p.1) (B.lower p) ≠ 0

/-- In the split-centre normalization, a choice of detecting finite tests produces a weak
cuspidal lift by the factored simple trace comparison. -/
def CyclicScalarLiftOfMatchedFiniteTestsStatement : Prop :=
  IsCyclicAlgebra σ l → 2 ≤ l → IsUnramifiedAtInfinitePlaces K L →
  CuspidalPairPoles.IsTrivialOnSplitCentre S →
  (∀ p : Vf, (P.localComponent p).IsIrreducible ∧
    IsAdmissible (P.localComponent p).representation) →
  HasCyclicScalarDetectingFiniteTests K L r σ l S P s₀ →
  ∃ T : CuspidalOperatorRealization L r, HasUnitaryCentralCharacter T ∧
    CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW} T.isoClass S.isoClass

set_option maxHeartbeats 17000000 in
/-- Select the lower summand of `S`, choose positive detecting archimedean factors, and
apply the comparison at a level containing its exceptional set and the ramification. -/
theorem cyclicScalarLiftOfMatchedFiniteTests :
    CyclicScalarLiftOfMatchedFiniteTestsStatement.{u, uV, uW} K L r σ l S P s₀ := by
  classical
  intro hσ hl hinf hsplit hlocal htests
  obtain ⟨D⟩ := nonempty_cyclicScalarCuspidalSpectra K L r σ
  obtain ⟨mF, hmF⟩ : ∃ mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion),
      ∀ a, (mF a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨mL, hmL⟩ : ∃ mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion),
      ∀ a, (mL a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨C⟩ := nonempty_cyclicScalarFactoredSpectra K L r σ mF mL D
    generalLinearIntegralFamilyTopology groupSchemeCuspidalRestrictedTraceFactorization hmF hmL
  obtain ⟨Q, ⟨Φ, hΦ, hcl⟩, _⟩ := cyclicScalarLowerSummandSelection K L r σ D S hsplit
  have hrange : LinearMap.range Φ ≤ Q.val :=
    le_of_le_of_eq (Submodule.le_topologicalClosure _) hcl
  obtain ⟨R, hR⟩ : ∃ R : Finset Vf, ∀ p : Vf, p ∉ R → ∀ q : FinitePlacesAbove L p,
      q.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    refine ⟨(Filter.eventually_cofinite.1 (eventually_ramificationIdx_eq_one K L)).toFinset,
      fun p hp q => ?_⟩
    have h : ¬¬∀ q : IsDedekindDomain.HeightOneSpectrum (𝓞 L), q.asIdeal.LiesOver p.asIdeal →
        q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      simpa using hp
    exact (not_not.1 h) q.1 q.2
  let t := s₀ ∪ (C.lower Q).exceptional ∪ R
  have hs₀ : s₀ ⊆ t := fun p hp => by simp [t, hp]
  have hQ : (C.lower Q).exceptional ⊆ t := fun p hp => by simp [t, hp]
  have hram (p : Vf) (hp : p ∉ t) (q : FinitePlacesAbove L p) :
      q.1.asIdeal.ramificationIdx (𝓞 K) = 1 := hR p (fun h => hp (by simp [t, h])) q
  obtain ⟨A, _, harch, harchQ⟩ :=
    cyclicScalarLowerArchimedeanPositivity K L r σ mF mL D C l hinf hσ hl hmF hmL Q
  obtain ⟨hUF, hUE, hbF, hbE, H, hH, _, c, hc, hcomp⟩ :=
    cyclicScalarFactoredSpectralComparisonAtLevel K L r σ mF mL D C t l A
      generalLinearBaseChangeGlobalMatching generalLinearBaseChangeBasePlaceTraceComparison
      hσ hmF hmL hram
  let hadm (p : Vf) := (hlocal p).2
  obtain ⟨B, hnorm, hne⟩ := htests hadm t hs₀ H hH
  have htr (p : Vf) (f : SchwartzBruhat (FiniteLocalGL K n p)) :
      Character.distribution (baseSpectralFiniteHaar K n p) ((C.lower Q).ρ p)
          ((C.lower Q).admissible p) (baseSpectralFiniteTest K n p f) =
        Character.distribution (finiteIntegralHaar K n p) (P.localComponent p).representation
          (hadm p) f :=
    cyclicScalarLowerPresentationFactor K L r σ mF mL D C Q S P Φ p
      hΦ hrange (hlocal p).1 (hadm p) f
  have hfin : cyclicScalarLowerFiniteProduct K L r σ mF mL D C l hUF H t B Q ≠ 0 := by
    unfold cyclicScalarLowerFiniteProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    have hp : p.1 ∈ t :=
      (Finset.mem_union.mp p.2).elim id (fun he => hQ he)
    simpa only [padRestrictedFiniteTests, dite_eq_left hp, htr] using hne ⟨p.1, hp⟩
  exact cyclicScalarLiftFromLowerFibre.{u, uV, uW} K L r σ mF mL D C l A hUF hUE
    hbF hbE H t c fundamentalLemma hσ (cyclicFiniteHaarNormalization_of_normalized K L r H hH)
    hc hram hcomp harch B Q S P hQ harchQ hfin hnorm hadm htr

end FiniteTestChoice

end Langlands.TraceFormula
