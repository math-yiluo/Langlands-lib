import Langlands.TraceFormula.CyclicScalarWeightsAtPlace
import Langlands.TraceFormula.CyclicScalarUniquePlaceBridge
import Langlands.TraceFormula.CuspidalSphericalTraceAssembly

/-! # The spherical trace comparison at a place with one place above, for a family of tests

The factored cyclic comparison, the spherical insertion and the factorization of the weights
at the distinguished place `v` give `HasCuspidalSphericalTraceComparison` at `v` for any family
of pairs of local tests at `v` that are the local pairs at `v` of matched finite tests with
fixed local pairs at the other places of the level, with the twisted trace of the component of
the upper cusp at the unique place above `v`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV uW uX


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance sphericalFamilyBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance sphericalFamilyBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance sphericalFamilyMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance sphericalFamilyMatrixBorel {R : Type*} [CommRing R]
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

private local instance sphericalFamilyBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance sphericalFamilyWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance sphericalFamilyWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance sphericalFamilyWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance sphericalFamilyBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance sphericalFamilyWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem sphericalFamilyWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => sphericalFamilyWeilCentral K L r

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

private local instance sphericalFamilyMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance sphericalFamilyMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance sphericalFamilyBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance sphericalFamilyBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance sphericalFamilyWeilLC (v : Vf) :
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

private local instance sphericalFamilyWeilTD (v : Vf) :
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

private local instance sphericalFamilyBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance sphericalFamilyWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance sphericalFamilyBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance sphericalFamilyWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section Insertion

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
  (H : CyclicLocalHaarData K L n)


set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "cE[" Q "]" => (C.twist Q).scale * operatorTrace (E := (C.upper Q).H)
  (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm (C.upper Q).archMeas _ hbE ∘L
    (C.twist Q).AInf)
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f
set_option hygiene false in
local notation "cF[" Q "]" => ((C.lower Q).scale : ℂ) * operatorTrace (E := (C.lower Q).H)
  (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm (C.lower Q).archMeas _ hbF)

set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] stableComparisonLocalSpaceAddCommGroup

private local instance sphericalFamilyUpperAlgebra (p : Vf) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance sphericalFamilyUpperModuleFinite (p : Vf) :
    Module.Finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance sphericalFamilyUpperModuleTopology (p : Vf) :
    IsModuleTopology (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance sphericalFamilyUpperT2 (p : Vf) :
    T2Space (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance sphericalFamilyUpperLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance sphericalFamilyUpperTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance sphericalFamilyLowerT2 (p : Vf) :
    T2Space (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) n
private local instance sphericalFamilyLowerLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) n
private local instance sphericalFamilyLowerTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) n

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (s : Finset Vf) (v : s) (F : ∀ p : {p : s // p ≠ v}, CyclicFiniteTestPair K L r σ l H p.1.1)
  (c : ℝ) (q : FinitePlacesAbove L v.1) (hq : ∀ q' : FinitePlacesAbove L v.1, q' = q)
  (U : Langlands.Automorphic.CuspidalOperatorRealization L r)
  (Pu : Langlands.Automorphic.CuspidalSpectralPresentation.{u, uW} U)

set_option hygiene false in
local notation "Tail" => {p : Vf // p ∉ s}
set_option hygiene false in
local notation "Fv" => (v.1).adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr v.1)
set_option hygiene false in
local notation "αv" => localGalois K L σ (.inr v.1)
set_option hygiene false in
local notation "τw" => (Pu.localComponent q.1).representation.comp
  (uniqueFiniteLocalMatrixEquiv K L n v.1 q hq).toMonoidHom
set_option hygiene false in
local notation "SU" => cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s
set_option hygiene false in
local notation "SF" => cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s


variable {X : Type uX} (lowerX : X → SchwartzBruhat (GeneralLinear n Fv))
  (upperX : X → SchwartzBruhat (GeneralLinear n Ev))

/-- **The spherical trace comparison at `v` for a family of tests.** Let `X` be a family of
pairs of local tests at `v`, with lower tests `lowerX` on `GL_n(F_v)` and upper tests `upperX`
on `GL_n` of the completed tensor algebra. Suppose the factored comparison holds at every level
containing `s` with one coefficient `c`; every member `x` of the family is the local pair at
`v` of matched finite tests at `s` with lower test `lowerX x` and grouped upper test
`upperX x`, whose local pairs at the other places of `s` are the fixed pairs `F`; the summands
of the unit supports have spherical characters `χU`, `χF` with the ratio formulas, bounds and
star compatibility; `i₀` is a fixed upper summand of the unit support which its characters
determine and which carries the Satake parameters of `Pu` off a finite set; the lower summands
of the unit support have presentations `Dp` with injective classes, unitary central
characters, irreducible components at `v`, Satake parameters off finite sets and traces at `v`
given by their factors; the twisted factor of `i₀` at `v` is the twisted trace of `τw`
against `B`; and the coefficient of `i₀` at `v` is nonzero. Then
`HasCuspidalSphericalTraceComparison` holds at `v` for `Pu`, the measure
`finiteIntegralHaar`, the lower tests `lowerX` and the twisted traces of `τw` against `B` at
the upper tests `upperX`. -/
def CyclicScalarSphericalTraceComparisonFamilyStatement : Prop :=
  FundamentalLemmaStatement.{u, u} → IsCyclicAlgebra σ l →
  CyclicFiniteHaarNormalization K L r H →
  (∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
    ∃ y y' : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) y ∧
      HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) y' ∧
      y' = (c : ℂ) * y) →
  (∀ x : X, ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
    (P.localPair v).lower = lowerX x ∧
    finiteWeilProductTest K L n v.1 (P.localPair v).upper = upperX x ∧
    ∀ p : {p : s // p ≠ v}, P.localPair p.1 = F p) →
  ∀ (hτ : IsAdmissible (τw)) (B : SigmaIntertwiner (F := Fv) (αv) n (τw)),
  ∀ (b : (p : Tail) → (q : FinitePlacesAbove L p.1) →
      UHA[p, q] →ₐ[ℂ] SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q.1)
        (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q)) →
  ∀ (χU : SU → (p : Tail) → (q : FinitePlacesAbove L p.1) → UHA[p, q] →ₐ[ℂ] ℂ)
    (χF : SF → (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
    (∀ (i : SU) (p : Tail) (h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q]),
      DE[i.1] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
        DE[i.1] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) *
          ∏ q, χU i p q (h q)) →
    (∀ (Q : Fixed) (p : Tail),
      DE[Q] p.1 (TestFunction.characteristic (UE p.1).isClopen (hUE p.1)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p.1, UHA[p, q],
        DE[Q] p.1 (weilSpectralFiniteTest K L r p.1
          (TestFunction.pullback (finiteTensorGLCoordinates K L p.1 n).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0) →
    (∀ (j : SF) (p : Tail) (x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      DF[j.1] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) =
        DF[j.1] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) * χF j p x) →
    (∀ (Q : D.ordinary) (p : Tail),
      DF[Q] p.1 (TestFunction.characteristic (UF p.1).isClopen (hUF p.1)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        DF[Q] p.1 (baseSpectralFiniteTest K n p.1 (finiteSphericalTest p.1 r x)) = 0) →
    (∀ (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]) (i : SU),
      ‖χU i p q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p.1 q.1) r)) →
    (∀ (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r) (j : SF),
      ‖χF j p h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p.1) r)) →
    (∀ (i : SU) (p : Tail) (q : FinitePlacesAbove L p.1) (h : UHA[p, q]),
      χU i p q (star h) = starRingEnd ℂ (χU i p q h)) →
    (∀ (j : SF) (p : Tail) (h : SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r),
      χF j p (star h) = starRingEnd ℂ (χF j p h)) →
  ∀ i₀ : SU, (∀ i : SU, (∀ p q, χU i p q = χU i₀ p q) → i = i₀) →
    (∀ᶠ p : Vf in Filter.cofinite,
      ∃ (hp : p ∉ s) (ht : ∀ q : FinitePlacesAbove L p, q.1 ∉ Pu.spectralSystem.exceptional),
        ∀ q : FinitePlacesAbove L p, IsSatakeCharacter (towerPadicField p q.1) r
          (Pu.spectralSystem.eigenvalues q.1 (ht q)) (χU i₀ ⟨p, hp⟩ q)) →
    (∀ φ : SchwartzBruhat (GeneralLinear n Ev),
      DE[i₀.1] v.1 (weilSpectralFiniteTest K L r v.1 φ) =
        twistedDistribution (finiteWeilProductHaar K L n v.1) (τw) hτ B.toLinearMap φ) →
    cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H s v F i₀.1 ≠ 0 →
  ∀ (S : SF → Langlands.Automorphic.CuspidalOperatorRealization K r)
    (Dp : ∀ j, Langlands.Automorphic.CuspidalSpectralPresentation.{u, uV} (S j))
    (hπ : ∀ j, IsAdmissible ((Dp j).localComponent v.1).representation),
    Function.Injective (fun j => (S j).isoClass) →
    (∀ j, Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S j) ∧
      ((Dp j).localComponent v.1).IsIrreducible) →
    (∀ j, ∀ᶠ p : Vf in Filter.cofinite,
      ∃ (hp : p ∉ s) (hs : p ∉ (Dp j).spectralSystem.exceptional),
        IsSatakeCharacter (CompletionPadic.padicField p) r
          ((Dp j).spectralSystem.eigenvalues p hs) (χF j ⟨p, hp⟩)) →
    (∀ (j : SF) (f : SchwartzBruhat (GeneralLinear n Fv)),
      DF[j.1] v.1 (baseSpectralFiniteTest K n v.1 f) =
        Character.distribution (finiteIntegralHaar K n v.1)
          ((Dp j).localComponent v.1).representation (hπ j) f) →
  HasCuspidalSphericalTraceComparison.{u, uV, uW, uX, u, u} v.1 U Pu (finiteIntegralHaar K n v.1)
    lowerX
    (fun x : X => twistedDistribution (finiteWeilProductHaar K L n v.1) (τw) hτ B.toLinearMap
      (upperX x))

set_option maxHeartbeats 12800000 in
/-- Proof of `CyclicScalarSphericalTraceComparisonFamilyStatement`: the index sets are the
unit supports and the exceptional set is `s`; the expansions come from the spherical
insertion applied to the tests chosen for each member of the family, and the identities at
`v` from the factorization of the weights at `v`. -/
theorem cyclicScalarSphericalTraceComparisonFamily :
    CyclicScalarSphericalTraceComparisonFamilyStatement.{u, uV, uW, uX} K L r σ mF mL D C l A
      hUF hUE hbF hbE H s v F c q hq U Pu lowerX upperX := by
  intro hFL hσ hvol hComp hIns hτ B b hb χU χF hχU hU0 hχF hF0 hUb hFb hUs hFs i₀ huniq hUSat
    hτB ha S Dp hπ hinj hloc hFSat htr
  let Px : X → CyclicMatchedFiniteTests K L r σ l H s := fun x => Classical.choose (hIns x)
  have hPx (x : X) : ((Px x).localPair v).lower = lowerX x ∧
      finiteWeilProductTest K L n v.1 ((Px x).localPair v).upper = upperX x ∧
      ∀ p : {p : s // p ≠ v}, (Px x).localPair p.1 = F p :=
    Classical.choose_spec (hIns x)
  have hPure (x : X) (S' : Finset Tail) (h : ∀ p : Tail, ∀ q : FinitePlacesAbove L p.1, UHA[p, q]) :
      ∃ A' B' : ℂ,
        HasSum (fun i : SU => cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s (Px x) i.1 *
          ∏ p ∈ S', ∏ q, χU i p q (h p q)) A' ∧
        HasSum (fun j : SF => cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s (Px x) j.1 *
          ∏ p ∈ S', ∏ q, χF j p (b p q (h p q))) B' ∧ A' = (c : ℂ) * B' := by
    obtain ⟨X₀, Y₀, hY, hX, hc⟩ := cyclicScalarSphericalInsertion K L r σ mF mL D C l A hUF hUE
      hbF hbE H s c hFL hσ hvol hComp b hb χU χF hχU hU0 hχF hF0 (Px x) S' h
    exact ⟨Y₀, X₀, hY, hX, hc⟩
  have hTw (x : X) : cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s (Px x) i₀.1 =
      cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H s v F i₀.1 *
        twistedDistribution (finiteWeilProductHaar K L n v.1) (τw) hτ B.toLinearMap (upperX x) :=
    (cyclicScalarUpperWeight_eq_away K L r σ mF mL D C l A hUE hbE H s v F (Px x) (hPx x).2.2
      i₀.1).trans (congrArg
        (fun z => cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H s v F i₀.1 * z)
        ((congrArg (fun φ => DE[i₀.1] v.1 (weilSpectralFiniteTest K L r v.1 φ))
          (hPx x).2.1).trans (hτB (upperX x))))
  have hOrd (j : SF) (x : X) :
      cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s (Px x) j.1 =
        cyclicScalarLowerAwayWeight K L r σ mF mL D C l A hUF hbF H s v F j.1 *
          Character.distribution (finiteIntegralHaar K n v.1)
            ((Dp j).localComponent v.1).representation (hπ j) (lowerX x) :=
    (cyclicScalarLowerWeight_eq_away K L r σ mF mL D C l A hUF hbF H s v F (Px x) (hPx x).2.2
      j.1).trans (congrArg
        (fun z => cyclicScalarLowerAwayWeight K L r σ mF mL D C l A hUF hbF H s v F j.1 * z)
        ((congrArg (fun f => DF[j.1] v.1 (baseSpectralFiniteTest K n v.1 f))
          (hPx x).1).trans (htr j (lowerX x))))
  unfold HasCuspidalSphericalTraceComparison
  refine ⟨SU, SF, s, ?_⟩
  intro V Hs Us
  exact ⟨b, χU, χF,
    fun i x => cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H s (Px x) i.1,
    fun j x => cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H s (Px x) j.1, (c : ℂ),
    hb, hUb, hFb, hUs, hFs, hPure, i₀, S, Dp, hπ,
    cyclicScalarUpperAwayWeight K L r σ mF mL D C l A hUE hbE H s v F i₀.1,
    fun j => cyclicScalarLowerAwayWeight K L r σ mF mL D C l A hUF hbF H s v F j.1,
    huniq, hinj, hloc, hUSat, hFSat, ha, hTw, hOrd⟩

end Insertion

end Langlands.TraceFormula
