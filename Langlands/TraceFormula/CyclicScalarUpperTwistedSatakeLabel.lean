import Langlands.TraceFormula.CyclicScalarUpperSummandUniqueness

/-! # Satake labels and uniqueness for twisted spherical characters of fixed Weil summands

The trace comparison of the cyclic scalar spectra computes the local factors of a twist-fixed
summand at a finite place `p` through the twisted trace against the intertwiner of the twist
factor. When the twisted trace of the characteristic function of the integral subgroup is
nonzero, a family of characters of the spherical Hecke algebras whose product gives the ratio of
twisted traces on spherical tests (`IsUpperTwistedSphericalCharacter`) also computes the ordinary
character on spherical tests (`CyclicScalarUpperTwistedCharacterOrdinaryStatement`). So the Satake
labels of `CyclicScalarUpperSatakeLabel` and the uniqueness of
`CyclicScalarUpperSummandUniqueness` hold for these characters
(`CyclicScalarUpperTwistedSatakeLabelStatement`, `CyclicScalarUpperTwistedSummandUniquenessStatement`).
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

universe u uV

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance upperTwistedMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance upperTwistedMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance upperTwistedFactorLC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n

private local instance upperTwistedFactorT2 (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : T2Space (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n

private local instance upperTwistedFactorTD (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n

section Upper

private local instance upperTwistedBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance upperTwistedBaseSmooth (K : Type u) [Field K] (n : ℕ) :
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

private local instance upperTwistedBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance upperTwistedWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance upperTwistedWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance upperTwistedWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance upperTwistedBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance upperTwistedWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem upperTwistedWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => upperTwistedWeilCentral K L r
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

private local instance upperTwistedWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.locallyCompactSpace_iff.mpr
    inferInstance
private local instance upperTwistedWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.totallyDisconnectedSpace
private local instance upperTwistedWeilT2 (v : Vf) : T2Space (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.t2Space
private local instance upperTwistedWeilFiniteHaar (v : Vf) : (μW v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear (r + 1) a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance upperTwistedBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance upperTwistedWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance upperTwistedRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance upperTwistedContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperTwistedSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperTwistedFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance upperTwistedRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance upperTwistedLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _



set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K (unitGaloisAut K L G σ) (.inr v)
set_option hygiene false in
local notation "one[" v "]" => TestFunction.characteristic
  (weilSpectralIntegralSubgroup K L (r + 1) v).isClopen
  (isCompact_localIntegralSubgroup K L (r + 1) v)

/-- The spherical test of the family of units is the characteristic function of the integral
subgroup of the finite Weil scheme points. -/
private theorem upperTwisted_unitTest (v : Vf) :
    weilSpectralSphericalTest K L r v (fun _ => 1) = one[v] := by
  ext x
  have h := congrArg (fun c => HeckeAlgebra.toTestFunction (μW v)
    (HeckeAlgebra.Corner.toHeckeAlgebra (μW v) (weilSpectralIntegralSubgroup K L (r + 1) v)
      (isCompact_weilSpectralIntegralSubgroup K L r v) c) x) (weilSpectralSphericalCorner_one K L r v)
  refine h.trans ?_
  change HeckeAlgebra.normalizedIndicator (μW v) (weilSpectralIntegralSubgroup K L (r + 1) v)
    (isCompact_weilSpectralIntegralSubgroup K L r v) x = _
  rw [HeckeAlgebra.normalizedIndicator_apply, TestFunction.characteristic_apply, measureReal_def,
    weilSpectralFiniteHaar_self]
  simp

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

/-- A family `χ` of characters of the spherical Hecke algebras of the completions of `L` above
`p` is a twisted spherical character of the fixed summand `Q` at `p`: the twisted trace of the
local factor of `Q` at `p`, against the intertwiner of the twist factor, on the characteristic
function of the integral subgroup is nonzero, and on the pulled-back tensor product of the
spherical tests of a family `h` it is that twisted trace times `∏ q, χ q (h q)`. -/
def IsUpperTwistedSphericalCharacter (Q : Fixed) (p : Vf)
    (χ : ∀ q : FinitePlacesAbove L p, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ) :
    Prop :=
  twistedDistribution (μW p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
      ((C.twist Q).A p).toLinearMap one[p] ≠ 0 ∧
  ∀ h : ∀ q : FinitePlacesAbove L p, SphericalHeckeAlgebra (towerPadicField p q.1) r,
    twistedDistribution (μW p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
        ((C.twist Q).A p).toLinearMap
        (weilSpectralFiniteTest K L r p
          (TestFunction.pullback (finiteTensorGLCoordinates K L p (r + 1)).toHomeomorph
            (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
      twistedDistribution (μW p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
          ((C.twist Q).A p).toLinearMap one[p] * ∏ q, χ q (h q)

/-- **Twisted spherical characters are ordinary spherical characters.** A twisted spherical
character of a fixed summand at `p` also computes the ordinary character of its local factor at
`p` on the spherical tests. -/
def CyclicScalarUpperTwistedCharacterOrdinaryStatement : Prop :=
  ∀ (Q : Fixed) (p : Vf)
    (χ : ∀ q : FinitePlacesAbove L p, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ),
    IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p χ →
    ∀ h : ∀ q : FinitePlacesAbove L p, SphericalHeckeAlgebra (towerPadicField p q.1) r,
      Character.distribution (μW p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
        (weilSpectralSphericalTest K L r p h) = ∏ q, χ q (h q)

set_option maxHeartbeats 20000000 in
/-- The nonzero twisted trace of the unit forces a nonzero fixed vector, so the factor has the
spherical characters of `weilSpectralSphericalCharacter`; their twisted product formula and the
given one have the same nonzero unit term, so the two families agree. -/
theorem cyclicScalarUpperTwistedCharacterOrdinary :
    CyclicScalarUpperTwistedCharacterOrdinaryStatement K L r σ mF mL D C := by
  classical
  intro Q p χ ⟨hne, hχ⟩ h
  let : IsAffine (W).X.left := upperTwistedWeilAffine K L r
  have hfix : fixedVectors ((C.upper Q).ρ p)
      (weilSpectralIntegralSubgroup K L (r + 1) p).toSubgroup ≠ ⊥ := by
    intro h0
    apply hne
    rw [← upperTwisted_unitTest K L r]
    exact twistedDistribution_weilSpectralSphericalTest_eq_zero K L r p _ _ h0 _ _
  obtain ⟨χ₀, hord, -, -, htw⟩ := weilSpectralSphericalCharacter K L r p ((C.upper Q).ρ p)
    ((C.upper Q).admissible p) ((C.upper Q).irreducible p)
    (RestrictedCuspidalTraceFactors.isUnitarizable (C := C.upper Q) (p := p)) hfix
  obtain ⟨-, hratio⟩ := htw (θ p).toMulEquiv ((C.twist Q).A p)
    (unitGalois_placeAut_mem_weilSpectralIntegralSubgroup K L r p σ)
  let : ∀ q : FinitePlacesAbove L p,
      Semiring (SphericalHeckeAlgebra (towerPadicField p q.1) r) := fun q =>
    inferInstanceAs (Semiring (SphericalHeckeAlgebra (towerPadicField p q.1) r))
  let : ∀ q : FinitePlacesAbove L p,
      Algebra ℂ (SphericalHeckeAlgebra (towerPadicField p q.1) r) := fun q =>
    inferInstanceAs (Algebra ℂ (SphericalHeckeAlgebra (towerPadicField p q.1) r))
  have heq : χ = χ₀ := prod_algHom_injective fun k => by
    have h1 := hχ k
    have h2 := hratio k
    rw [← weilSpectralSphericalTest_eq_weilSpectralFiniteTest K L r p k] at h1
    rw [upperTwisted_unitTest K L r] at h2
    exact mul_left_cancel₀ hne (h1.symm.trans h2)
  rw [heq]
  exact hord h

variable [CompactSpace (AdeleQuotient L)] (Q : Fixed) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uV} R)

/-- **Satake labels of twisted spherical characters.** For a fixed summand `Q` containing the
classes of a cuspidal realization `R` over `L` with a presentation `P`, at all but finitely many
finite places `p` of `K` every place above `p` is outside the exceptional set of `P`, and every
twisted spherical character of `Q` at `p` is the family of Satake characters at the eigenvalues
of `P`. -/
def CyclicScalarUpperTwistedSatakeLabelStatement : Prop :=
  ∀ Φ : R.Space →ₗ[ℂ] SE,
  (∀ f : R.Space, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  ∀ᶠ p : Vf in Filter.cofinite,
    ∃ hv : ∀ q : FinitePlacesAbove L p, q.1 ∉ P.spectralSystem.exceptional,
      ∀ χ : ∀ q : FinitePlacesAbove L p,
          SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ,
        IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p χ →
        ∀ q : FinitePlacesAbove L p,
          IsSatakeCharacter (towerPadicField p q.1) r
            (P.spectralSystem.eigenvalues q.1 (hv q)) (χ q)

/-- Combine `cyclicScalarUpperTwistedCharacterOrdinary` with `cyclicScalarUpperSatakeLabel` at
the places where every place above avoids the exceptional set of `P`. -/
theorem cyclicScalarUpperTwistedSatakeLabel :
    CyclicScalarUpperTwistedSatakeLabelStatement K L r σ mF mL D C Q R P := by
  intro Φ hΦ hQ
  filter_upwards [eventually_forall_above_notMem (K := K) P.spectralSystem.exceptional]
    with p hp
  exact ⟨hp, fun χ hχ => cyclicScalarUpperSatakeLabel K L r σ mF mL D C Q R P p Φ hΦ hQ hp χ
    (cyclicScalarUpperTwistedCharacterOrdinary K L r σ mF mL D C Q p χ hχ)⟩

/-- **Twisted spherical characters separate the fixed Weil summands.** Assume the recovery of
cuspidal classes over `L` from Euler polynomials. If two fixed summands have, at every finite
place `p` of `K` outside a finite set `s`, twisted spherical characters `χ₁ p` and `χ₂ p` and these
agree, then the summands are equal. -/
def CyclicScalarUpperTwistedSummandUniquenessStatement : Prop :=
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{u, u} L →
  ∀ (Q₁ Q₂ : Fixed) (s : Finset Vf)
    (χ₁ χ₂ : ∀ (p : {p : Vf // p ∉ s}) (q : FinitePlacesAbove L p.1),
      SphericalHeckeAlgebra (towerPadicField p.1 q.1) r →ₐ[ℂ] ℂ),
    (∀ p : {p : Vf // p ∉ s}, IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q₁ p.1 (χ₁ p)) →
    (∀ p : {p : Vf // p ∉ s}, IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q₂ p.1 (χ₂ p)) →
    (∀ p q, χ₁ p q = χ₂ p q) → Q₁ = Q₂

/-- Both families compute the ordinary characters, which therefore agree outside `s`, and
`cyclicScalarUpperSummandUniqueness` applies. -/
theorem cyclicScalarUpperTwistedSummandUniqueness :
    CyclicScalarUpperTwistedSummandUniquenessStatement K L r σ mF mL D C := by
  intro hrec Q₁ Q₂ s χ₁ χ₂ h₁ h₂ heq
  refine cyclicScalarUpperSummandUniqueness K L r σ mF mL D C hrec Q₁ Q₂ ?_
  filter_upwards [s.eventually_cofinite_notMem] with v hv h
  rw [cyclicScalarUpperTwistedCharacterOrdinary K L r σ mF mL D C Q₁ v _ (h₁ ⟨v, hv⟩) h,
    cyclicScalarUpperTwistedCharacterOrdinary K L r σ mF mL D C Q₂ v _ (h₂ ⟨v, hv⟩) h]
  exact Finset.prod_congr rfl fun q _ => by rw [heq ⟨v, hv⟩ q]

end Upper

end Langlands.TraceFormula
