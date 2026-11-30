import Langlands.TraceFormula.CyclicScalarAssemblyPremises
import Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonFamily
import Langlands.TraceFormula.CyclicScalarStableSummandOfGaloisStable
import Langlands.TraceFormula.CyclicScalarUpperTwistedSatakeLabel
import Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters
import Langlands.TraceFormula.CyclicScalarLowerSummandPresentations
import Langlands.TraceFormula.CyclicScalarSummandCharacterData
import Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonProof
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.BaseChange.UnramifiedBaseChangeHom
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Discharge of the spherical trace comparison at a place with one place above

Let `L/K` be a cyclic extension of number fields of degree `l ≥ 2` with generator `σ`, let
`n = r + 1`, and let `v` be a finite place of `K` with exactly one place `q` of `L` above it.
Let `U` be a `σ`-stable cuspidal operator realization of `GL_n` over `L` that is trivial on the
split centre, with a spectral presentation `Pu` whose component at `q` is irreducible and
admissible. This file derives `HasCuspidalSphericalTraceComparison` at `v` for a family of
test pairs `(lowerX x, upperX x)` at `v`, from the global matching statement, the fundamental
lemma, the recovery of cuspidal Euler constituents over `L`, the unramifiedness of `L/K` at the
infinite places, and a choice of tests at the other places of the level
(`CyclicScalarPlaceTestChoice`).

This is the localization step of Arthur–Clozel, *Simple algebras, base change, and the advanced
theory of the trace formula*, Chapter 1, §6.3 (pp. 54–57): the tests at the auxiliary places
are fixed, the spherical tests outside a finite set of places vary, and the identity at `v` is
obtained by factorization from the global identity of twisted and ordinary traces, before the
sum over the fibre is collapsed.

## Main declarations

* `CyclicScalarLocalComponentIrreducibleAdmissible` and
  `CyclicScalarSphericalTraceComparisonAt`: the hypothesis on the component of `Pu` at `q` and
  the comparison at a place, both as functions of the place.
* `cyclicScalarSphericalTraceComparison_atLevel`: the comparison at `v` from data at one
  level `s`.
* `CyclicScalarPlaceTestChoice`: the choice of test pairs at the places of the level other
  than `v`.
* `CyclicScalarSphericalTraceComparisonDischargeStatement` and its proof
  `cyclicScalarSphericalTraceComparisonDischarge`.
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

private local instance dischargeBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance dischargeBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance dischargeMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance dischargeMatrixBorel {R : Type*} [CommRing R]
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

private local instance dischargeBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance dischargeWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance dischargeWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance dischargeWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance dischargeBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance dischargeWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem dischargeWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => dischargeWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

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

private local instance dischargeMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance dischargeMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance dischargeBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance dischargeBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance dischargeWeilLC (v : Vf) :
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

private local instance dischargeWeilTD (v : Vf) :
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

private local instance dischargeBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance dischargeWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance dischargeBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance dischargeWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance dischargeArchimedeanLC (F : Type u) [Field F] [NumberField F] (k : ℕ)
    (a : InfinitePlace F) : LocallyCompactSpace (GeneralLinear k a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → a.Completion))
  infer_instance

set_option hygiene false in
local notation "DE[" Q "]" => fun (p : Vf) (φ : SchwartzBruhat (PlaceGroupPoints K W (.inr p))) =>
  twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
    ((C.twist Q).A p).toLinearMap φ
set_option hygiene false in
local notation "DF[" Q "]" => fun (p : Vf) (f : SchwartzBruhat (PlaceGroupPoints K G (.inr p))) =>
  Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f
set_option hygiene false in
local notation "UHA[" p "," q "]" => SphericalHeckeAlgebra (towerPadicField (p).1 (q).1) r

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] stableComparisonLocalSpaceAddCommGroup

private local instance dischargeUpperAlgebra (p : Vf) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance dischargeUpperModuleFinite (p : Vf) :
    Module.Finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance dischargeUpperModuleTopology (p : Vf) :
    IsModuleTopology (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance dischargeUpperT2 (p : Vf) :
    T2Space (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance dischargeUpperLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance dischargeUpperTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (LocalBaseChangeAlgebra K L (.inr p)) n
private local instance dischargeLowerT2 (p : Vf) :
    T2Space (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) n
private local instance dischargeLowerLC (p : Vf) :
    LocallyCompactSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) n
private local instance dischargeLowerTD (p : Vf) :
    TotallyDisconnectedSpace (GeneralLinear n (p.adicCompletion K)) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) n

section PlaceComparison

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (x : Vf) (q : FinitePlacesAbove L x) (hq : ∀ q' : FinitePlacesAbove L x, q' = q)
  (U : Langlands.Automorphic.CuspidalOperatorRealization L r)
  (Pu : Langlands.Automorphic.CuspidalSpectralPresentation.{u, uW} U)
  {X : Type uX} (lowerX : X → SchwartzBruhat (GeneralLinear n (x.adicCompletion K)))
  (upperX : X → SchwartzBruhat (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr x))))

/-- The component of the presentation `Pu` at the place `q` of `L` is irreducible and
admissible.

It is stated as a function of the place `x` below `q`, so that the instance at a place `v` and
the instance at the same place viewed as an element of a finite set of places are compared
argument by argument. -/
def CyclicScalarLocalComponentIrreducibleAdmissible : Prop :=
  (Pu.localComponent q.1).IsIrreducible ∧ (Pu.localComponent q.1).IsAdmissible

/-- The spherical trace comparison at the finite place `x` of `K`, where `q` is the only place
of `L` above `x`. Let `τ` be the component of `Pu` at `q`, viewed as a representation of
`GL_n(E_x)` through `uniqueFiniteLocalMatrixEquiv`, where `E_x` is
`LocalBaseChangeAlgebra K L (.inr x)`. The assertion is that `τ` is admissible and has an
intertwiner `B` with its conjugate under the local Galois action of `σ`, such that
`HasCuspidalSphericalTraceComparison` holds at `x` for `U`, `Pu`, the measure
`finiteIntegralHaar K n x`, the lower tests `lowerX` and the twisted traces of `τ` against `B`
at the upper tests `upperX y` for the measure `finiteWeilProductHaar K L n x`.

It is stated as a function of the place `x`, for the same reason as
`CyclicScalarLocalComponentIrreducibleAdmissible`. -/
def CyclicScalarSphericalTraceComparisonAt : Prop :=
  ∃ (hτ : IsAdmissible ((Pu.localComponent q.1).representation.comp
      (uniqueFiniteLocalMatrixEquiv K L n x q hq).toMonoidHom))
    (B : SigmaIntertwiner (F := x.adicCompletion K) (localGalois K L σ (.inr x)) n
      ((Pu.localComponent q.1).representation.comp
        (uniqueFiniteLocalMatrixEquiv K L n x q hq).toMonoidHom)),
    HasCuspidalSphericalTraceComparison.{u, uV, uW, uX, u, u} x U Pu (finiteIntegralHaar K n x)
      lowerX
      (fun y : X => twistedDistribution (finiteWeilProductHaar K L n x)
        ((Pu.localComponent q.1).representation.comp
          (uniqueFiniteLocalMatrixEquiv K L n x q hq).toMonoidHom) hτ B.toLinearMap (upperX y))

end PlaceComparison

section Level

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

set_option maxHeartbeats 12800000 in
/-- The spherical trace comparison at `v` from data at one level `s ∋ v`. The premises are:
the fundamental lemma, the recovery of cuspidal Euler constituents over `L`, `IsCyclicAlgebra
σ l` and the normalization of the finite Haar measures of `H`; the factored spectral comparison
with coefficient `c` at every level `t ⊇ s`; that the places of `L` above the places outside
`s` are unramified over `K`; a `σ`-fixed twisted summand `Qf` containing the Weil forms
`Φ f` of the class of `U`, with exceptional set in `s` and nonzero archimedean twisted trace
for `A`; the irreducibility and admissibility of the component of `Pu` at `q`; that every
member of the family is the local pair at `v` of matched finite tests at `s` with local pairs
`F p` at the other places `p` of `s`; and that the twisted traces of `Qf` at these `F p` are
nonzero. -/
theorem cyclicScalarSphericalTraceComparison_atLevel
    (hFL : FundamentalLemmaStatement.{u, u})
    (hrec : Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{u, u} L)
    (hσ : IsCyclicAlgebra σ l)
    (hHf : ∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L n p)
    (hComp : ∀ t : Finset Vf, s ⊆ t → ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
      ∃ y y' : ℂ, HasSum (cyclicScalarLowerWeight K L r σ mF mL D C l A hUF hbF H t P) y ∧
        HasSum (cyclicScalarUpperWeight K L r σ mF mL D C l A hUE hbE H t P) y' ∧
        y' = (c : ℂ) * y)
    (hRs : ∀ p : Vf, p ∉ s → ∀ q' : FinitePlacesAbove L p,
      q'.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (Qf : Fixed) (Φ : U.Space →ₗ[ℂ] SE)
    (hΦ : ∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f))
    (hRange : LinearMap.range Φ ≤ Qf.1.val)
    (hQexc : (C.twist Qf).exceptional ⊆ s)
    (harch : operatorTrace (E := (C.upper Qf).H)
      (integratedIsometricAction μ∞E (C.upper Qf).σ (C.upper Qf).archNorm (C.upper Qf).archMeas _
        hbE ∘L (C.twist Qf).AInf) ≠ 0)
    (hia : CyclicScalarLocalComponentIrreducibleAdmissible K L r v.1 q U Pu)
    (hIns : ∀ x : X, ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
      (P.localPair v).lower = lowerX x ∧
      finiteWeilProductTest K L n v.1 (P.localPair v).upper = upperX x ∧
      ∀ p : {p : s // p ≠ v}, P.localPair p.1 = F p)
    (hloc : ∀ p : {p : s // p ≠ v},
      DE[Qf] p.1.1 (weilSpectralFiniteTest K L r p.1.1
        (finiteWeilProductTest K L n p.1.1 (F p).upper)) ≠ 0) :
    CyclicScalarSphericalTraceComparisonAt.{u, uV, uW, uX} K L r σ v.1 q hq U Pu lowerX upperX := by
  obtain ⟨hirr, hadm⟩ := hia
  obtain ⟨hτ, B, hτB⟩ := cyclicScalarUpperPresentationFactor K L r σ mF mL D C Qf U Pu Φ v.1 q hq
    hΦ hRange hirr hadm
  have hbex (p : Tail) (q' : FinitePlacesAbove L p.1) :
      ∃ b : SphericalHeckeAlgebra (towerPadicField p.1 q'.1) r →ₐ[ℂ]
          SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r,
        q'.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        IsUnramifiedBaseChangeHom (CompletionPadic.padicField p.1) (towerPadicField p.1 q'.1)
          (q'.1.asIdeal.inertiaDeg (𝓞 K)) r b := by
    obtain ⟨b, hb⟩ := (unramifiedBaseChangeHom (CompletionPadic.residuePrime p.1)
      (CompletionPadic.padicField p.1) (towerPadicField p.1 q'.1)
      (q'.1.asIdeal.inertiaDeg (𝓞 K)) r).exists
    exact ⟨b, hRs p.1 p.2 q', hb⟩
  choose b hb using hbex
  obtain ⟨χU, χF, S, Dp, hπ, ⟨hχU, hU0, hχF, hF0, hUb, hFb, hUs, hFs⟩, ⟨hinj, hlocS, hFSat, htr⟩⟩ :=
    cyclicScalarSummandCharacterData.{u, uV} K L r σ mF mL D C hUF hUE s v
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : SU, i₀.1 = Qf :=
    ⟨⟨Qf, mem_cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s Qf hQexc⟩, rfl⟩
  subst hi₀
  have huniq : ∀ i : SU, (∀ p q, χU i p q = χU i₀ p q) → i = i₀ := fun i h =>
    Subtype.ext (cyclicScalarUpperTwistedSummandUniqueness K L r σ mF mL D C hrec i.1 i₀.1 s
      (χU i) (χU i₀) (fun p => ⟨i.2 p.1 p.2, hχU i p⟩) (fun p => ⟨i₀.2 p.1 p.2, hχU i₀ p⟩) h)
  have hUSat : ∀ᶠ p : Vf in Filter.cofinite,
      ∃ (hp : p ∉ s) (ht : ∀ q : FinitePlacesAbove L p, q.1 ∉ Pu.spectralSystem.exceptional),
        ∀ q : FinitePlacesAbove L p, IsSatakeCharacter (towerPadicField p q.1) r
          (Pu.spectralSystem.eigenvalues q.1 (ht q)) (χU i₀ ⟨p, hp⟩ q) := by
    filter_upwards [cyclicScalarUpperTwistedSatakeLabel K L r σ mF mL D C i₀.1 U Pu Φ hΦ hRange,
      s.eventually_cofinite_notMem] with p hp hps
    obtain ⟨ht, hχ⟩ := hp
    exact ⟨hps, ht, hχ (χU i₀ ⟨p, hps⟩) ⟨i₀.2 p hps, hχU i₀ ⟨p, hps⟩⟩⟩
  have ha := cyclicScalarUpperAwayWeight_ne_zero K L r σ mF mL D C l A hUE hbE H s v F i₀.1 hQexc
    harch hloc
  have hvol := cyclicFiniteHaarNormalization_of_normalized K L r H hHf
  exact Exists.intro hτ (Exists.intro B (cyclicScalarSphericalTraceComparisonFamily.{u, uV, uW, uX}
    K L r σ mF mL D C l A hUF hUE hbF hbE H s v F c q hq U Pu lowerX upperX hFL hσ hvol hComp hIns
    hτ B b hb χU χF hχU hU0 hχF hF0 hUb hFb hUs hFs i₀ huniq hUSat hτB ha S Dp hπ hinj hlocS hFSat
    htr))

end Level


section Discharge

attribute [local instance] Classical.decEq

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  (l : ℕ) (v : Vf) (q : FinitePlacesAbove L v) (hq : ∀ q' : FinitePlacesAbove L v, q' = q)
  (U : Langlands.Automorphic.CuspidalOperatorRealization L r)
  (Pu : Langlands.Automorphic.CuspidalSpectralPresentation.{u, uW} U)
  {X : Type uX} (lowerX : X → SchwartzBruhat (GeneralLinear n (v.adicCompletion K)))
  (upperX : X → SchwartzBruhat (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v))))

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- A choice of test pairs at the places other than `v`, for the family `(lowerX, upperX)`
at `v`. For all archimedean measures `mF`, `mL`, cuspidal spectra `D`, factored spectra `C`, every
`σ`-fixed twisted summand `Q` and every linear map `Φ` from the space of `U` to the cuspidal
spectrum whose values are Weil forms of the class of `U` and lie in `Q`, there is a finite set
`s₁` of finite places with the following property. For every finite set `s ⊇ s₁` containing
`v` and all local Haar data `H` that are normalized at the finite places, there are test pairs
`F p` at the places `p ≠ v` of `s` such that:

* every `x : X` is the local pair at `v` of matched finite tests at `s` whose local pairs at
  the other places of `s` are the `F p`;
* the twisted trace of `Q` at every place `p ≠ v` of `s` is nonzero at the test `F p`. -/
def CyclicScalarPlaceTestChoice : Prop :=
  ∀ (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
    (D : CyclicScalarCuspidalSpectra K L r σ) (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
    (Q : Fixed) (Φ : U.Space →ₗ[ℂ] SE),
    (∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f)) →
    LinearMap.range Φ ≤ Q.1.val →
    ∃ s₁ : Finset Vf, ∀ (s : Finset Vf) (hv : v ∈ s), s₁ ⊆ s →
      ∀ H : CyclicLocalHaarData K L n,
        (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
          H.upper (.inr p) = finiteWeilProductHaar K L n p) →
        ∃ F : ∀ p : {p : s // p ≠ ⟨v, hv⟩}, CyclicFiniteTestPair K L r σ l H p.1.1,
          (∀ x : X, ∃ P : CyclicMatchedFiniteTests K L r σ l H s,
            (P.localPair ⟨v, hv⟩).lower = lowerX x ∧
            finiteWeilProductTest K L n v (P.localPair ⟨v, hv⟩).upper = upperX x ∧
            ∀ p : {p : s // p ≠ ⟨v, hv⟩}, P.localPair p.1 = F p) ∧
          ∀ p : {p : s // p ≠ ⟨v, hv⟩},
            twistedDistribution (μE p.1.1) ((C.upper Q).ρ p.1.1) ((C.upper Q).admissible p.1.1)
              ((C.twist Q).A p.1.1).toLinearMap (weilSpectralFiniteTest K L r p.1.1
                (finiteWeilProductTest K L n p.1.1 (F p).upper)) ≠ 0

/-- The spherical trace comparison at a place with one place above, discharged. Assume the
global matching statement, the fundamental lemma, the recovery of cuspidal Euler constituents
over `L`, that `σ` generates `L/K` with `l ≥ 2`, and that `L/K` is unramified at the infinite
places. Assume also that `U` is `σ`-stable and trivial on the split centre, and that the
component of `Pu` at `q` is irreducible and admissible. Then a choice of tests at the other
places (`CyclicScalarPlaceTestChoice`) implies the comparison at `v`
(`CyclicScalarSphericalTraceComparisonAt`). -/
def CyclicScalarSphericalTraceComparisonDischargeStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  FundamentalLemmaStatement.{u, u} →
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{u, u} L →
  IsCyclicAlgebra σ l → 2 ≤ l → IsUnramifiedAtInfinitePlaces K L →
  U.isoClass.IsGaloisStable σ → CuspidalPairPoles.IsTrivialOnSplitCentre U →
  (Pu.localComponent q.1).IsIrreducible → (Pu.localComponent q.1).IsAdmissible →
  CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX →
  CyclicScalarSphericalTraceComparisonAt.{u, uV, uW, uX} K L r σ v q hq U Pu lowerX upperX

/-- The comparison at `v` for fixed archimedean Haar measures `mF`, `mL`, cuspidal spectra
`D`, factored spectra `C` and a `σ`-fixed twisted summand `Qf` containing the Weil forms of
`U`. The archimedean convolution comes from
`exists_cyclicScalarUpperArchimedeanTraceDetection`. The level and the factored comparison
come from `cyclicScalarFactoredSpectralComparison`, with the level enlarged to contain `s₁`,
`v`, the exceptional set of `Qf` and the places that ramify in `L`. The tests come from the
test choice. -/
theorem cyclicScalarSphericalTraceComparison_ofSpectra
    (hGM : GeneralLinearBaseChangeGlobalMatchingStatement.{u})
    (hFL : FundamentalLemmaStatement.{u, u})
    (hrec : Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{u, u} L)
    (hσ : IsCyclicAlgebra σ l) (hl : 2 ≤ l) (hinf : IsUnramifiedAtInfinitePlaces K L)
    (hia : CyclicScalarLocalComponentIrreducibleAdmissible K L r v q U Pu)
    (hTC : CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX)
    (hmF : ∀ a, (mF a).IsHaarMeasure) (hmL : ∀ a, (mL a).IsHaarMeasure)
    (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
    (Qf : Fixed) (Φ : U.Space →ₗ[ℂ] SE)
    (hΦ : ∀ f, IsWeilFormClass K L r Z zE (Φ f).val (U.realization.toContinuous f))
    (hRange : LinearMap.range Φ ≤ Qf.1.val) :
    CyclicScalarSphericalTraceComparisonAt.{u, uV, uW, uX} K L r σ v q hq U Pu lowerX upperX := by
  obtain ⟨A, _hbA, -, harch⟩ := exists_cyclicScalarUpperArchimedeanTraceDetection K L r σ mF mL D
    C Qf l hσ hl hinf hmF hmL
  obtain ⟨s₁, hs₁⟩ := hTC mF mL D C Qf Φ hΦ hRange
  obtain ⟨R, hR⟩ : ∃ R : Finset Vf, ∀ p : Vf, p ∉ R → ∀ q' : FinitePlacesAbove L p,
      q'.1.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    refine ⟨(Filter.eventually_cofinite.1 (eventually_ramificationIdx_eq_one K L)).toFinset,
      fun p hp q' => ?_⟩
    have : ¬¬∀ q : IsDedekindDomain.HeightOneSpectrum (𝓞 L), q.asIdeal.LiesOver p.asIdeal →
        q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      simpa using hp
    exact (not_not.1 this) q'.1 q'.2
  obtain ⟨hUF, hUE, hbF, hbE, s, hs, H, hHf, -, c, -, hComp⟩ :=
    cyclicScalarFactoredSpectralComparison K L r σ mF mL D C
      (s₁ ∪ {v} ∪ (C.twist Qf).exceptional ∪ R) l A hGM
      generalLinearBaseChangeBasePlaceTraceComparison hσ hmF hmL
  have hv : v ∈ s := hs (by simp)
  have hs₁s : s₁ ⊆ s := fun p hp => hs (by simp [hp])
  have hQexc : (C.twist Qf).exceptional ⊆ s := fun p hp => hs (by simp [hp])
  have hRs (p : Vf) (hp : p ∉ s) (q' : FinitePlacesAbove L p) :
      q'.1.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    hR p (fun h => hp (hs (by simp [h]))) q'
  obtain ⟨F, hIns, hloc⟩ := hs₁ s hv hs₁s H hHf
  exact cyclicScalarSphericalTraceComparison_atLevel.{u, uV, uW, uX} K L r σ mF mL D C l A hUF hUE
    hbF hbE H s ⟨v, hv⟩ F c q hq U Pu lowerX upperX hFL hrec hσ hHf hComp hRs Qf Φ hΦ hRange
    hQexc harch hia hIns hloc

/-- Proof of `CyclicScalarSphericalTraceComparisonDischargeStatement`. -/
theorem cyclicScalarSphericalTraceComparisonDischarge :
    CyclicScalarSphericalTraceComparisonDischargeStatement.{u, uV, uW, uX} K L r σ l v q hq U Pu
      lowerX upperX := by
  intro hGM hFL hrec hσ hl hinf hstab hsplit hirr hadm hTC
  obtain ⟨D⟩ := nonempty_cyclicScalarCuspidalSpectra K L r σ
  obtain ⟨mF, hmF⟩ : ∃ mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion),
      ∀ a, (mF a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨mL, hmL⟩ : ∃ mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion),
      ∀ a, (mL a).IsHaarMeasure := ⟨fun _ => Measure.haar, fun _ => inferInstance⟩
  obtain ⟨C⟩ := nonempty_cyclicScalarFactoredSpectra K L r σ mF mL D
    generalLinearIntegralFamilyTopology groupSchemeCuspidalRestrictedTraceFactorization hmF hmL
  obtain ⟨Q, ⟨hQ, Φ, hΦ, hcl⟩, -⟩ := cyclicScalarStableSummandOfGaloisStable K L r σ D U hstab
    hsplit
  obtain ⟨Qf, rfl⟩ : ∃ Qf : Fixed, Qf.1 = Q := ⟨⟨Q, hQ⟩, rfl⟩
  have hRange : LinearMap.range Φ ≤ Qf.1.val := by
    rw [← hcl]
    exact Submodule.le_topologicalClosure _
  exact cyclicScalarSphericalTraceComparison_ofSpectra.{u, uV, uW, uX} K L r σ mF mL D l v q hq U Pu
    lowerX upperX hGM hFL hrec hσ hl hinf (And.intro hirr hadm) hTC hmF hmL C Qf Φ hΦ hRange

end Discharge

end Langlands.TraceFormula
