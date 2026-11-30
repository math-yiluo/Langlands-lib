import Langlands.TraceFormula.CyclicScalarUpperSatakeLabel
import Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationProof
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons
import Langlands.TraceFormula.CuspidalSphericalTraceAssembly

/-! # Spherical characters separate the fixed Weil summands

For a finite extension `L/K` of number fields, every twist-fixed summand of the cuspidal
spectrum of the Weil restriction of `GL_(r+1)` is the closure of the `L²` classes of a cuspidal
realization over `L` (`CyclicScalarUpperSummandRealizationStatement`). Under the recovery of
cuspidal classes from their Euler polynomials over `L`
(`Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt`), two such summands whose
local factors have the same character on every spherical test at all but finitely many places
of `K` are equal (`CyclicScalarUpperSummandUniquenessStatement`). The Satake labels of
`Langlands.TraceFormula.CyclicScalarUpperSatakeLabel` give equal Euler polynomials
(`cyclicScalarUpper_sameEulerPolynomials`), and multiplicity one identifies the realizations.
See the paired Markdown. -/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance upperUniqueMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance upperUniqueMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance upperUniqueFactorLC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n

private local instance upperUniqueFactorT2 (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : T2Space (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n

private local instance upperUniqueFactorTD (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n

/-- A family of algebra characters is determined by the products of its values on families
of elements. -/
theorem prod_algHom_injective {Q : Type*} [Fintype Q] [DecidableEq Q] {H : Q → Type*}
    [∀ q, Semiring (H q)] [∀ q, Algebra ℂ (H q)] {χ₁ χ₂ : ∀ q, H q →ₐ[ℂ] ℂ}
    (h : ∀ x : ∀ q, H q, ∏ q, χ₁ q (x q) = ∏ q, χ₂ q (x q)) : χ₁ = χ₂ :=
  productSphericalCharacter_injective (MonoidHom.ext h)

/-- All places of `L` above all but finitely many places of `K` avoid a given finite set. -/
theorem eventually_forall_above_notMem {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (T : Finset (Langlands.Global.FinitePlace L)) :
    ∀ᶠ v : Langlands.Global.FinitePlace K in Filter.cofinite,
      ∀ q : FinitePlacesAbove L v, q.1 ∉ T := by
  rw [Filter.eventually_cofinite]
  refine (T.finite_toSet.image (IsDedekindDomain.HeightOneSpectrum.under (𝓞 K))).subset ?_
  intro v hv
  change ¬ ∀ q : FinitePlacesAbove L v, q.1 ∉ T at hv
  simp only [not_forall, not_not] at hv
  obtain ⟨q, hq⟩ := hv
  refine ⟨q.1, hq, ?_⟩
  have hlies : q.1.asIdeal.LiesOver v.asIdeal := q.2
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact hlies.over.symm

/-- Cuspidal realizations with the same underlying realization are equal. -/
theorem cuspidalOperatorRealization_eq_of_realization_eq {F : Type u} [Field F]
    [NumberField F] [CompactSpace (AdeleQuotient F)] {n : ℕ}
    {R R' : CuspidalOperatorRealization F n} (h : R.realization = R'.realization) : R = R' := by
  cases R
  cases R'
  cases h
  rfl

section Upper

private local instance upperUniqueBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance upperUniqueBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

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

private local instance upperUniqueBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance upperUniqueWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance upperUniqueWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance upperUniqueWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance upperUniqueBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance upperUniqueWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem upperUniqueWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => upperUniqueWeilCentral K L r
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πE" =>
  fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "μW" => weilSpectralFiniteHaar K L (r + 1)

private local instance upperUniqueWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.locallyCompactSpace_iff.mpr
    inferInstance
private local instance upperUniqueWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.totallyDisconnectedSpace
private local instance upperUniqueWeilT2 (v : Vf) : T2Space (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.t2Space
private local instance upperUniqueWeilFiniteHaar (v : Vf) : (μW v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear (r + 1) a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance upperUniqueBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance upperUniqueWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance upperUniqueRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance upperUniqueContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperUniqueSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperUniqueFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance upperUniqueRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance upperUniqueLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _


/-- Two classes in `L²` of the positive quotient of the Weil group carried by the same
continuous function are equal. -/
private theorem upperUnique_isWeilFormClass_eq
    {x y : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K W Z zE)}
    {f : Langlands.Automorphic.ContinuousRationalFunctions L (r + 1)}
    (hx : IsWeilFormClass K L r Z zE x f) (hy : IsWeilFormClass K L r Z zE y f) : x = y := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hab : a = b := by
    ext1 q
    exact Quotient.inductionOn q fun g => (ha g).trans (hb g).symm
  subst b
  exact Lp.ext (hxa.trans hyb.symm)

variable [CompactSpace (AdeleQuotient L)]

/-- **A cuspidal realization in each fixed Weil summand.** Every twist-fixed summand `Q` of the
cuspidal spectrum of the Weil restriction `Res_{L/K} GL_(r+1)` is the closure of the `L²`
classes `Ψ f` of the vectors `f` of a cuspidal realization `R` of `GL_(r+1)` over `L`. -/
def CyclicScalarUpperSummandRealizationStatement (Q : Fixed) : Prop :=
  ∃ (R : CuspidalOperatorRealization L r) (Ψ : R.Space →ₗ[ℂ] SE),
    (∀ f : R.Space, IsWeilFormClass K L r Z zE (Ψ f).val (R.realization.toContinuous f)) ∧
      (LinearMap.range Ψ).topologicalClosure = Q.1.val

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
/-- The summand is a nonzero closed irreducible invariant subspace, so the Library realization
of such summands applies. -/
theorem cyclicScalarUpperSummandRealization (Q : Fixed) :
    CyclicScalarUpperSummandRealizationStatement K L r σ D Q := by
  let : IsAffine (W).X.left := upperUniqueWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := upperUniqueWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := upperUniqueWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    upperUniqueWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  exact weilGeneralLinearCuspidalSummandRealization K L r parabolicDynamic
    hGE Z zE hiE PUnit zIso hcE Q.1.val (D.twisted_irreducible Q.1.val Q.1.2)

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

/-- **Spherical characters separate the fixed Weil summands.** Assume Jacquet–Shalika
recovery of cuspidal constituents from Euler polynomials over `L`
(`CuspidalEulerConstituentRecoveryAt L`). If two twist-fixed summands `Q₁` and `Q₂` of the
cuspidal spectrum of the Weil restriction `Res_{L/K} GL_(r+1)` have local factors with the
same character on every spherical test at all but finitely many finite places of `K`, then
`Q₁ = Q₂`. -/
def CyclicScalarUpperSummandUniquenessStatement : Prop :=
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{u, u} L →
  ∀ Q₁ Q₂ : Fixed,
    (∀ᶠ v : Vf in Filter.cofinite,
      ∀ h : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r,
        Character.distribution (μW v) ((C.upper Q₁).ρ v) ((C.upper Q₁).admissible v)
            (weilSpectralSphericalTest K L r v h) =
          Character.distribution (μW v) ((C.upper Q₂).ρ v) ((C.upper Q₂).admissible v)
            (weilSpectralSphericalTest K L r v h)) →
    Q₁ = Q₂

/-- Let `Q₁` and `Q₂` be twist-fixed summands containing the classes of cuspidal realizations
`R₁` and `R₂` over `L`, with spectral presentations `P₁` and `P₂`. If the local factors of `Q₁`
and `Q₂` have the same character on every spherical test at all but finitely many places of
`K`, then the spectral systems of `P₁` and `P₂` have the same Euler polynomials outside a
finite set. -/
theorem cyclicScalarUpper_sameEulerPolynomials (Q₁ Q₂ : Fixed)
    (R₁ R₂ : CuspidalOperatorRealization L r)
    (P₁ : CuspidalSpectralPresentation.{u, uV} R₁) (P₂ : CuspidalSpectralPresentation.{u, uW} R₂)
    (Ψ₁ : R₁.Space →ₗ[ℂ] SE) (Ψ₂ : R₂.Space →ₗ[ℂ] SE)
    (hΨ₁ : ∀ f : R₁.Space, IsWeilFormClass K L r Z zE (Ψ₁ f).val (R₁.realization.toContinuous f))
    (hQ₁ : LinearMap.range Ψ₁ ≤ Q₁.1.val)
    (hΨ₂ : ∀ f : R₂.Space, IsWeilFormClass K L r Z zE (Ψ₂ f).val (R₂.realization.toContinuous f))
    (hQ₂ : LinearMap.range Ψ₂ ≤ Q₂.1.val)
    (hdist : ∀ᶠ v : Vf in Filter.cofinite,
      ∀ h : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r,
        Character.distribution (μW v) ((C.upper Q₁).ρ v) ((C.upper Q₁).admissible v)
            (weilSpectralSphericalTest K L r v h) =
          Character.distribution (μW v) ((C.upper Q₂).ρ v) ((C.upper Q₂).admissible v)
            (weilSpectralSphericalTest K L r v h)) :
    P₁.spectralSystem.SameEulerPolynomials P₂.spectralSystem := by
  classical
  have hfix (Q : Fixed) (v : Vf) (hu : v ∉ (C.upper Q).exceptional) :
      fixedVectors ((C.upper Q).ρ v) (weilSpectralIntegralSubgroup K L (r + 1) v).toSubgroup ≠
        ⊥ := by
    intro h0
    have h1 := ((C.upper Q).unitFixedLine v hu).2
    rw [h0, finrank_bot] at h1
    exact zero_ne_one h1
  have hgood : ∀ᶠ v : Vf in Filter.cofinite, ∀ q : FinitePlacesAbove L v,
      ∀ (h₁ : q.1 ∉ P₁.spectralSystem.exceptional) (h₂ : q.1 ∉ P₂.spectralSystem.exceptional),
        P₁.spectralSystem.eulerPolynomial q.1 h₁ = P₂.spectralSystem.eulerPolynomial q.1 h₂ := by
    filter_upwards [hdist, eventually_forall_above_notMem (K := K) P₁.spectralSystem.exceptional,
      eventually_forall_above_notMem (K := K) P₂.spectralSystem.exceptional,
      (C.upper Q₁).exceptional.eventually_cofinite_notMem,
      (C.upper Q₂).exceptional.eventually_cofinite_notMem] with v hv hv₁ hv₂ hu₁ hu₂
    intro q h₁ h₂
    obtain ⟨χ₁, hχ₁, -⟩ := weilSpectralSphericalCharacter K L r v ((C.upper Q₁).ρ v)
      ((C.upper Q₁).admissible v) ((C.upper Q₁).irreducible v)
      (RestrictedCuspidalTraceFactors.isUnitarizable (C := C.upper Q₁) (p := v)) (hfix Q₁ v hu₁)
    obtain ⟨χ₂, hχ₂, -⟩ := weilSpectralSphericalCharacter K L r v ((C.upper Q₂).ρ v)
      ((C.upper Q₂).admissible v) ((C.upper Q₂).irreducible v)
      (RestrictedCuspidalTraceFactors.isUnitarizable (C := C.upper Q₂) (p := v)) (hfix Q₂ v hu₂)
    have hS₁ := cyclicScalarUpperSatakeLabel K L r σ mF mL D C Q₁ R₁ P₁ v Ψ₁ hΨ₁ hQ₁ hv₁ χ₁ hχ₁
    have hS₂ := cyclicScalarUpperSatakeLabel K L r σ mF mL D C Q₂ R₂ P₂ v Ψ₂ hΨ₂ hQ₂ hv₂ χ₂ hχ₂
    let : ∀ q : FinitePlacesAbove L v,
        Semiring (SphericalHeckeAlgebra (towerPadicField v q.1) r) := fun q =>
      inferInstanceAs (Semiring (SphericalHeckeAlgebra (towerPadicField v q.1) r))
    let : ∀ q : FinitePlacesAbove L v,
        Algebra ℂ (SphericalHeckeAlgebra (towerPadicField v q.1) r) := fun q =>
      inferInstanceAs (Algebra ℂ (SphericalHeckeAlgebra (towerPadicField v q.1) r))
    have hχ : χ₁ = χ₂ :=
      prod_algHom_injective fun h => (hχ₁ h).symm.trans ((hv h).trans (hχ₂ h))
    subst hχ
    exact congrArg Eigenvalues.eulerPolynomial
      (eq_of_standardHeckeScalar_eq _ fun i => (hS₁ q i).symm.trans (hS₂ q i))
  exact Langlands.Automorphic.Unramified.eventually_cofinite_of_forall_above (F := K)
    (P := fun w => ∀ (h₁ : w ∉ P₁.spectralSystem.exceptional)
      (h₂ : w ∉ P₂.spectralSystem.exceptional),
        P₁.spectralSystem.eulerPolynomial w h₁ = P₂.spectralSystem.eulerPolynomial w h₂) hgood

/-- Each summand is the closure of the classes of a cuspidal realization over `L`, which has a
spectral presentation. At almost every place both local factors have one spherical
character, the product of Satake characters at the eigenvalues of the presentations, so the
Euler polynomials agree. Recovery identifies the two classes, multiplicity one identifies the
realizations, and the summands are the closures of the same classes. -/
theorem cyclicScalarUpperSummandUniqueness :
    CyclicScalarUpperSummandUniquenessStatement K L r σ mF mL D C := by
  intro hrec Q₁ Q₂ hdist
  obtain ⟨R₁, Ψ₁, hΨ₁, hcl₁⟩ := cyclicScalarUpperSummandRealization K L r σ D Q₁
  obtain ⟨R₂, Ψ₂, hΨ₂, hcl₂⟩ := cyclicScalarUpperSummandRealization K L r σ D Q₂
  obtain ⟨A₁, hA₁I, hA₁A⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r R₁
  obtain ⟨P₁, -⟩ := R₁.exists_presentation_of_finiteSlice A₁ hA₁I hA₁A
  obtain ⟨A₂, hA₂I, hA₂A⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence L r R₂
  obtain ⟨P₂, -⟩ := R₂.exists_presentation_of_finiteSlice A₂ hA₂I hA₂A
  have hsame := cyclicScalarUpper_sameEulerPolynomials K L r σ mF mL D C Q₁ Q₂ R₁ R₂ P₁ P₂
    Ψ₁ Ψ₂ hΨ₁ (le_of_le_of_eq (Submodule.le_topologicalClosure _) hcl₁)
    hΨ₂ (le_of_le_of_eq (Submodule.le_topologicalClosure _) hcl₂) hdist
  have hc := HeckeIsolation.eq_of_sameEulerPolynomials hrec
    (c₀ := PositiveRankCuspidalClass.ofFixedRank R₁.isoClass)
    (c₁ := PositiveRankCuspidalClass.ofFixedRank R₂.isoClass)
    (s₀ := P₁.spectralSystem) (s₁ := P₂.spectralSystem)
    ⟨R₁, P₁, rfl, rfl⟩ ⟨R₂, P₂, rfl, rfl⟩ hsame
  have hR : R₁ = R₂ := cuspidalOperatorRealization_eq_of_realization_eq
    (cuspidalOperatorMultiplicityOne L r R₁ R₂
      ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff R₁ R₂).mp hc))
  subst hR
  have hΨ : Ψ₁ = Ψ₂ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact upperUnique_isWeilFormClass_eq K L r (hΨ₁ f) (hΨ₂ f)
  subst hΨ
  apply Subtype.ext
  apply Subtype.ext
  exact hcl₁.symm.trans hcl₂

end Upper

end Langlands.TraceFormula
