import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.WeilCuspidalGroupedFactorIdentification
import Langlands.TraceFormula.WeilSpectralSphericalCharacter
import Langlands.TraceFormula.CuspidalLocalSphericalCharacter
import Langlands.TraceFormula.LocalFactorTraceCoordinates
import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Satake labels of the spherical characters of fixed Weil summands

For a finite extension `L/K` of number fields, the twist-fixed summands of the cuspidal
spectrum of the Weil restriction of `GL_(r+1)` carry local factors at the finite places `v` of
`K`, representations of the scheme points at `v`, identified with `∏ q, GL_(r+1)(L_q)` over the
places `q` of `L` above `v`. This module proves that when such a summand contains the `L²`
classes of a cuspidal realization over `L` with a spectral presentation, every family of
characters of the spherical Hecke algebras of the `L_q` computing the character of the local
factor at a place `v` all of whose places above are unramified for the presentation is the
family of Satake characters at the eigenvalues of the presentation
(`CyclicScalarUpperSatakeLabelStatement`). The two general steps are the character of a
representation equivalent to an external tensor product on spherical tests
(`distribution_weilSpectralSphericalTest_of_external`) and the identification of the
characters when the factors carry spherical scalars (`eq_of_external_hasSphericalScalar`).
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

universe u v w uV

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance upperLabelMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance upperLabelMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance upperLabelFactorLC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n

private local instance upperLabelFactorSC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    SecondCountableTopology (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_secondCountableTopology (w.adicCompletion F) n

private local instance upperLabelFactorT2 (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) : T2Space (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n

private local instance upperLabelFactorTD (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n

private local instance upperLabelFactorSigmaFinite (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (w : Langlands.Global.FinitePlace F) : SigmaFinite (finiteIntegralHaar F n w) := by
  let := Langlands.Global.FiniteCompletion.valuativeRel w
  let := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  let := LocalFieldTopology.generalLinear_sigmaCompactSpace (w.adicCompletion F) n
  infer_instance

section External

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (r : ℕ) (p : Langlands.Global.FinitePlace K)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Q" => FinitePlacesAbove L p
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L (r + 1) p
set_option hygiene false in
local notation "μQ" => fun q : FinitePlacesAbove L p => finiteIntegralHaar L (r + 1) q.1
set_option hygiene false in
local notation "D" => weilSpectralProductCoordinates K L r p

private local instance upperLabelSchemeMeasurable :
    MeasurableSpace (PlaceGroupPoints K W (.inr p)) := borel _
private local instance upperLabelSchemeBorel :
    BorelSpace (PlaceGroupPoints K W (.inr p)) := ⟨rfl⟩
private local instance upperLabelSchemeLC :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
private local instance upperLabelSchemeTD :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.symm.totallyDisconnectedSpace
private local instance upperLabelSchemeT2 : T2Space (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.symm.t2Space
private local instance upperLabelSchemeHaar : (μE).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) p

variable {V : FinitePlacesAbove L p → Type v} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
  (π : ∀ q : FinitePlacesAbove L p, Representation ℂ (FiniteLocalGL L (r + 1) q.1) (V q))
  (hπ : ∀ q : FinitePlacesAbove L p, IsAdmissible (π q))
  {X : Type w} [AddCommGroup X] [Module ℂ X]
  (ρ : Representation ℂ (PlaceGroupPoints K W (.inr p)) X) (hρ : IsAdmissible ρ)

/-- If a representation of the finite Weil scheme points at `p` is equivalent, through the
coordinates `weilSpectralProductCoordinates`, to the external tensor product of
representations of the groups `GL_(r+1)(L_q)`, then its character on the spherical test of a
family `h` is the product of the characters of the factors on the spherical tests of the
`h q`. -/
theorem distribution_weilSpectralSphericalTest_of_external
    (E : Representation.Equiv ((FiniteTensor.external π).comp (D).toMonoidHom) ρ)
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) =
      ∏ q, Character.distribution (μQ q) (π q) (hπ q) (finiteTowerSphericalTest q r (h q)) := by
  classical
  let m : Measure (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) := Measure.pi μQ
  let t : ∀ q : Q, SchwartzBruhat (FiniteLocalGL L (r + 1) q.1) :=
    fun q => finiteTowerSphericalTest q r (h q)
  have hext := FiniteTensor.isAdmissible_external π hπ
  have hD : Measurable (D : PlaceGroupPoints K W (.inr p) →
      ∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) := (D).continuous.measurable
  have hDs : Measurable ((D).symm : (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) →
      PlaceGroupPoints K W (.inr p)) := (D).symm.continuous.measurable
  have hmap : m.map (D).symm = μE := by
    change (Measure.pi μQ).map (D).symm = μE
    rw [← (weilSpectralFiniteHaar_measurePreserving K L r p).map_eq, Measure.map_map hDs hD]
    have hc : (((D).symm : (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) →
        PlaceGroupPoints K W (.inr p)) ∘ D) = id := funext fun x => (D).symm_apply_apply x
    rw [hc, Measure.map_id]
  have htest : weilSpectralSphericalTest K L r p h =
      TestFunction.pullback (D).toHomeomorph (SchwartzBruhat.piTensor t) := by
    ext x
    rw [weilSpectralSphericalTest_apply]
    rfl
  have key : ∀ (ν : Measure (PlaceGroupPoints K W (.inr p))) [ν.IsHaarMeasure],
      m.map (D).symm = ν →
      Character.distribution ν ρ hρ
          (TestFunction.pullback (D).toHomeomorph (SchwartzBruhat.piTensor t)) =
        Character.distribution m (FiniteTensor.external π) hext (SchwartzBruhat.piTensor t) := by
    intro ν _ hν
    subst hν
    exact localFactor_distribution_eq D m ρ hρ (FiniteTensor.external π) hext E _
  have hprod := twistedDistribution_external_piTensor μQ π hπ (fun _ => 1) t
  have h1 : PiTensorProduct.map (fun q => (1 : Module.End ℂ (V q))) = 1 :=
    PiTensorProduct.map_id
  rw [h1, twistedDistribution_one] at hprod
  simp only [twistedDistribution_one] at hprod
  rw [htest, key μE hmap]
  exact hprod

include hπ in
/-- If moreover every spherical function `h` at `q` acts on the factor `π q` as a scalar
`χ' q h` times the characteristic function of the integral subgroup, and the character of the
representation on spherical tests is the product of the values of a family of characters `χ`,
then `χ = χ'`. -/
theorem eq_of_external_hasSphericalScalar
    (E : Representation.Equiv ((FiniteTensor.external π).comp (D).toMonoidHom) ρ)
    (χ' : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ)
    (hχ' : ∀ (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r),
      HasSphericalScalar (G := FiniteLocalGL L (r + 1) q.1) (π q)
        (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))
        (fun g => h g) (χ' q h))
    (χ : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ)
    (hχ : ∀ h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r,
      Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) = ∏ q, χ q (h q)) :
    χ = χ' := by
  classical
  let u (q : Q) : SchwartzBruhat (FiniteLocalGL L (r + 1) q.1) :=
    TestFunction.characteristic (FiniteAdelicGL.localIntegral L (r + 1) q.1).isClopen
      (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1)
  let c (q : Q) : ℂ := Character.distribution (μQ q) (π q) (hπ q) (u q)
  have hfac (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r) :
      Character.distribution (μQ q) (π q) (hπ q) (finiteTowerSphericalTest q r h) =
        χ' q h * c q := by
    have hs := ((hχ' q h).scaling (μQ q) (finiteIntegralHaar_self L (r + 1) q.1)
      (finiteTowerSphericalTest q r h) (u q) (fun _ => rfl) (fun _ => rfl)).2 (hπ q) 1
    simpa only [twistedDistribution_one] using hs
  have hall (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
      ∏ q, χ q (h q) = (∏ q, χ' q (h q)) * ∏ q, c q := by
    rw [← hχ h, distribution_weilSpectralSphericalTest_of_external K L r p π hπ ρ hρ E h,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => hfac q (h q)
  have hc : ∏ q, c q = 1 := by
    have h1 := hall (fun _ => 1)
    simp only [map_one, Finset.prod_const_one, one_mul] at h1
    exact h1.symm
  have hprod (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
      ∏ q, χ q (h q) = ∏ q, χ' q (h q) := by
    rw [hall h, hc, mul_one]
  funext q
  apply AlgHom.ext
  intro x
  let e : ∀ j : Q, SphericalHeckeAlgebra (towerPadicField p j.1) r :=
    Function.update (β := fun j : Q => SphericalHeckeAlgebra (towerPadicField p j.1) r)
      (fun _ => 1) q x
  have hv (ν : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ) :
      ∏ j, ν j (e j) = ν q x := by
    rw [Finset.prod_eq_single_of_mem q (Finset.mem_univ q)]
    · change ν q (Function.update (β := fun j : Q => SphericalHeckeAlgebra (towerPadicField p j.1) r)
        (fun _ => 1) q x q) = ν q x
      rw [Function.update_self]
    · intro j _ hj
      change ν j (Function.update (β := fun j : Q => SphericalHeckeAlgebra (towerPadicField p j.1) r)
        (fun _ => 1) q x j) = 1
      rw [Function.update_of_ne hj, map_one]
  rw [← hv χ, ← hv χ', hprod]

end External

section Upper

private local instance upperLabelBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance upperLabelBaseSmooth (K : Type u) [Field K] (n : ℕ) :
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

private local instance upperLabelBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance upperLabelWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance upperLabelWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance upperLabelWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance upperLabelBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance upperLabelWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem upperLabelWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => upperLabelWeilCentral K L r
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

private local instance upperLabelWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.locallyCompactSpace_iff.mpr
    inferInstance
private local instance upperLabelWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.totallyDisconnectedSpace
private local instance upperLabelWeilT2 (v : Vf) : T2Space (PlaceGroupPoints K W (.inr v)) :=
  (weilSpectralProductCoordinates K L r v).toHomeomorph.symm.t2Space
private local instance upperLabelWeilFiniteHaar (v : Vf) : (μW v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear (r + 1) a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance upperLabelBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance upperLabelWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance upperLabelRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance upperLabelContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperLabelSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance upperLabelFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance upperLabelRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance upperLabelLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  [CompactSpace (AdeleQuotient L)] (Q : Fixed) (R : CuspidalOperatorRealization L r)
  (P : CuspidalSpectralPresentation.{u, uV} R) (v : Vf)

set_option maxHeartbeats 11500000 in
/-- The factor of the fixed summand at `v` is the external tensor product of the
presented components, read through the Weil completion coordinates. -/
theorem cyclicScalarUpperExternalEquiv
    (Φ : R.Space →ₗ[ℂ] SE)
    (hΦ : ∀ f : R.Space, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f))
    (hQ : LinearMap.range Φ ≤ Q.1.val)
    (hρI : ∀ q : FinitePlacesAbove L v, (P.localComponent q.1).IsIrreducible)
    (hρA : ∀ q : FinitePlacesAbove L v, (P.localComponent q.1).IsAdmissible) :
    Nonempty (Representation.Equiv
      ((FiniteTensor.external (fun q : FinitePlacesAbove L v =>
        (P.localComponent q.1).representation)).comp
        (weilSpectralProductCoordinates K L r v).toMonoidHom) ((C.upper Q).ρ v)) := by
  let : IsAffine (W).X.left := upperLabelWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := upperLabelWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := upperLabelWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    upperLabelWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : ∀ v : Vf, LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := upperLabelWeilLC K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    upperLabelWeilTD K L r
  let : ∀ v : Vf, T2Space (PlaceGroupPoints K W (.inr v)) := upperLabelWeilT2 K L r
  let : ∀ p : Vf, (μW p).IsHaarMeasure := upperLabelWeilFiniteHaar K L r
  have hClosed : IsClosed (Q.1.val : Set SE) := (D.twisted_irreducible Q.1.val Q.1.2).2.1
  have hCl : (LinearMap.range Φ).topologicalClosure ≤ Q.1.val :=
    Submodule.topologicalClosure_minimal _ hQ hClosed
  have hIso : ∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints K W (.inr v)) V'),
      IsSmooth ρ' → ρ'.IsIrreducible →
      ∀ j : V' →ₗ[ℂ] SE, j ≠ 0 → LinearMap.range j ≤ (LinearMap.range Φ).topologicalClosure →
        (∀ y x, j (ρ' y x) = πE (ofPlace K W (.inr v) y) (j x)) →
        ∃ E : V' ≃ₗ[ℂ] (C.upper Q).V v, ∀ y x, E (ρ' y x) = (C.upper Q).ρ v y (E x) := by
    intro V' _ _ ρ' hS hI j hj hjP hjCov
    obtain ⟨E⟩ := (C.upper Q).localUniqueness v V' ρ' hS hI j hj (hjP.trans hCl) hjCov
    exact ⟨E.toLinearEquiv, fun y x => E.toIntertwiningMap.isIntertwining _ _ y x⟩
  exact weilCuspidalGroupedFactorEquiv.{u, uV, u} K L r v parabolicDynamic hGE Z zE
    hiE PUnit zIso hcE R Φ hΦ _ rfl P hρA hρI _ ((C.upper Q).ρ v) hIso

/-- **Satake labels of a fixed Weil summand.** Let `Q` be a twist-fixed summand of the
cuspidal spectrum of the Weil restriction `Res_{L/K} GL_(r+1)` containing the `L²` classes
`Φ f` of the vectors `f` of a cuspidal realization `R` of `GL_(r+1)` over `L`, and let `P` be a
spectral presentation of `R`. Let `v` be a finite place of `K` all of whose places `q` above
in `L` lie outside the exceptional set of `P`. If a family `χ` of characters of the spherical
Hecke algebras of the completions `L_q` computes the character of the local factor of `Q` at
`v` on spherical tests, as the product `∏ q, χ q (h q)`, then each `χ q` is the Satake
character at the eigenvalues of `P` at `q`. -/
def CyclicScalarUpperSatakeLabelStatement : Prop :=
  ∀ Φ : R.Space →ₗ[ℂ] SE,
  (∀ f : R.Space, IsWeilFormClass K L r Z zE (Φ f).val (R.realization.toContinuous f)) →
  LinearMap.range Φ ≤ Q.1.val →
  ∀ (hv : ∀ q : FinitePlacesAbove L v, q.1 ∉ P.spectralSystem.exceptional)
    (χ : ∀ q : FinitePlacesAbove L v,
      SphericalHeckeAlgebra (towerPadicField v q.1) r →ₐ[ℂ] ℂ),
    (∀ h : ∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (towerPadicField v q.1) r,
      Character.distribution (μW v) ((C.upper Q).ρ v) ((C.upper Q).admissible v)
        (weilSpectralSphericalTest K L r v h) = ∏ q, χ q (h q)) →
    ∀ q : FinitePlacesAbove L v,
      IsSatakeCharacter (towerPadicField v q.1) r (P.spectralSystem.eigenvalues q.1 (hv q))
        (χ q)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 11500000 in
/-- Local uniqueness in the summand identifies its factor at `v` with the external tensor
product of the components of `P` above `v`; each component carries its Satake character as
a spherical scalar, so the product formula forces `χ` to be that family. -/
theorem cyclicScalarUpperSatakeLabel :
    CyclicScalarUpperSatakeLabelStatement K L r σ mF mL D C Q R P v := by
  intro Φ hΦ hQ hv χ hχ
  let : IsAffine (W).X.left := upperLabelWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := upperLabelWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := upperLabelWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    upperLabelWeilUnimodular K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : ∀ v : Vf, LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := upperLabelWeilLC K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    upperLabelWeilTD K L r
  let : ∀ v : Vf, T2Space (PlaceGroupPoints K W (.inr v)) := upperLabelWeilT2 K L r
  let : ∀ p : Vf, (μW p).IsHaarMeasure := upperLabelWeilFiniteHaar K L r
  have hρI : ∀ w : FinitePlacesAbove L v, (P.localComponent w.1).IsIrreducible := fun w =>
    (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero w.1).mpr
      (P.unramified.irreducible w.1 (hv w))
  have hρA : ∀ w : FinitePlacesAbove L v, (P.localComponent w.1).IsAdmissible := fun w =>
    (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero w.1).mpr
      (P.unramified.admissible w.1 (hv w))
  obtain ⟨E⟩ := cyclicScalarUpperExternalEquiv K L r σ mF mL D C Q R P v Φ hΦ hQ hρI hρA
  choose χ' hχ'S _ hχ'H using fun q : FinitePlacesAbove L v =>
    cuspidalTowerSphericalCharacter.{u, uV} R P v q (hv q)
  have heq := eq_of_external_hasSphericalScalar K L r v
    (fun w : FinitePlacesAbove L v => (P.localComponent w.1).representation) hρA
    ((C.upper Q).ρ v) ((C.upper Q).admissible v) E χ' hχ'H χ hχ
  intro q
  rw [heq]
  exact hχ'S q

end Upper

end Langlands.TraceFormula
