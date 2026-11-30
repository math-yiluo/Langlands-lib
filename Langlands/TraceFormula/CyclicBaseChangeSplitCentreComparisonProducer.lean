import Langlands.TraceFormula.CyclicScalarEllipticTestChoice
import Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityOfSplitCentreComparison
import Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeGaloisStability

/-! # The spherical comparison producer on the split centre

`CyclicBaseChangeSplitCentreComparisonProducerStatement` asks, for every datum of the elliptic
twisted trace identity with both number fields in one universe and both cuspidal realizations
trivial on their positive split centres, for the spherical trace comparison
`CyclicBaseChangeSphericalComparisonAt` at the base place `v` for the elliptic norm test pairs.
This module proves it from named premises: the global matching statement, the fundamental
lemma, the recovery of cuspidal Euler constituents, the matching of cusp forms at a place with
a supercuspidal component, and the nonvanishing of twisted traces on regular tests.

## Main declarations

* `cyclicScalarPlaceTestChoice_elliptic`: the elliptic norm test pairs at a place `v` with one
  place above satisfy the test choice `CyclicScalarPlaceTestChoice`, with the cusp-form place
  `v'`.
* `CyclicBaseChangeSplitCentreComparisonProducerOfPremisesStatement` and its proof
  `cyclicBaseChangeSplitCentreComparisonProducer`: the premises give
  `CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, u, u}`, through
  `cyclicScalarSphericalTraceComparisonDischarge`.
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

universe u uV uW uI uJ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance placeChoiceBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance placeChoiceBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance placeChoiceMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance placeChoiceMatrixBorel {R : Type*} [CommRing R]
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

private local instance placeChoiceBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance placeChoiceWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance placeChoiceWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance placeChoiceWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance placeChoiceBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance placeChoiceWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem placeChoiceWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => placeChoiceWeilCentral K L r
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
private local instance placeChoiceUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance placeChoiceUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance placeChoiceUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance placeChoiceWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n)
private local instance placeChoiceWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace
private local instance placeChoiceWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance placeChoiceWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance placeChoiceRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance placeChoiceContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance placeChoiceSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance placeChoiceFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance placeChoiceRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance placeChoiceLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

set_option hygiene false in
local notation "XellAt[" v "]" => {x : SchwartzBruhat (GeneralLinear n Ev[v]) ×
    SchwartzBruhat (GeneralLinear n Fv[v]) //
  IsEllipticNormTestPair (F := Fv[v]) (E := Ev[v]) (localGalois K L σ (.inr v)) l
    (finiteIntegralHaar K n v) (finiteWeilProductHaar K L n v) x.1 x.2}

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

omit [CompactSpace (AdeleQuotient K)] in
set_option maxHeartbeats 9500000 in
/-- **The elliptic family satisfies the test choice at a place with one place above.** Let `v`
be a finite place of `K` with exactly one place of `L` above it, and `v' ≠ v` a finite place
with exactly one place `q` of `L` above it, at which the presentation `P` of `U` has a
supercuspidal component. Assume the matching of cusp forms at a supercuspidal place and the
nonvanishing of twisted traces on regular tests. Then the family of elliptic norm test pairs
`x = (φ, f)` at `v`, with lower test `f` and upper test `φ`, satisfies
`CyclicScalarPlaceTestChoice`, with the finite set `{v, v'}`. -/
theorem cyclicScalarPlaceTestChoice_elliptic
    (hCusp : TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u})
    (hNV : TwistedTraceRegularNonvanishingStatement.{u, u, u})
    (l : ℕ) (hσ : IsCyclicAlgebra σ l) (v : Vf)
    (hv : ∃ w : FinitePlacesAbove L v, ∀ w' : FinitePlacesAbove L v, w' = w)
    (v' : Vf) (hv' : v' ≠ v) (q : FinitePlacesAbove L v')
    (hq : ∀ q' : FinitePlacesAbove L v', q' = q)
    (U : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} U)
    (hSC : (P.localComponent q.1).IsSupercuspidal) :
    CyclicScalarPlaceTestChoice K L r σ l v U (X := XellAt[v])
      (fun x => x.val.2) (fun x => x.val.1) := by
  classical
  intro mF mL D C Q Φ hΦ hR
  refine ⟨{v, v'}, fun s hvs hs H hH => ?_⟩
  have hv's : v' ∈ s := hs (by simp)
  have haux : (⟨v', hv's⟩ : s) ≠ ⟨v, hvs⟩ := fun h => hv' (congrArg Subtype.val h)
  exact cyclicScalarEllipticTestChoice K L r σ mF mL D C l H s ⟨v, hvs⟩ ⟨v', hv's⟩ Q U P Φ q
    haux hCusp hNV hσ hH hΦ hR hq hSC hv

/-- **The spherical comparison producer from its premises.** The global matching statement,
the fundamental lemma, the recovery of cuspidal Euler constituents in the universes `(u, u)`
and `(u, uW)`, the matching of cusp forms at a supercuspidal place and the nonvanishing of
twisted traces on regular tests imply
`CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, u, u}`. -/
def CyclicBaseChangeSplitCentreComparisonProducerOfPremisesStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  FundamentalLemmaStatement.{u, u} →
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, u} →
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uW} →
  TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u} →
  TwistedTraceRegularNonvanishingStatement.{u, u, u} →
  CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, u, u}

/-- Proof of `CyclicBaseChangeSplitCentreComparisonProducerOfPremisesStatement`. -/
theorem cyclicBaseChangeSplitCentreComparisonProducer :
    CyclicBaseChangeSplitCentreComparisonProducerOfPremisesStatement.{u, uV, uW} := by
  intro hGM hFL hRec hRecW hCusp hNV F E _ _ _ _ _ _ _ _ σ l hl hσ v w hw v' w' hv' hw' r S T P
    _hS hT hsc hsc' hbc _D _hirr _hadm
  obtain ⟨hI, hA, -⟩ := hsc
  have hTC := cyclicScalarPlaceTestChoice_elliptic F E r σ hCusp hNV l hσ v ⟨w, hw⟩ v' hv' w'
    hw' T P hsc'
  have hstab : T.isoClass.IsGaloisStable σ :=
    Langlands.Automorphic.Unramified.cuspidalWeakBaseChangeGaloisStability.{u, u, uV, uW} hRecW
      F E r S.isoClass T.isoClass hbc σ
  have key := cyclicScalarSphericalTraceComparisonDischarge.{u, uV, uW, u} F E r σ l v w hw T P
    _ _ hGM hFL (hRec E) hσ hl.two_le ‹_› hstab hT hI hA hTC
  exact cyclicBaseChangeSphericalComparisonAt_of_uniquePlace hσ v w hw P key

end Langlands.TraceFormula
