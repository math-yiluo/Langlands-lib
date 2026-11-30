import Langlands.TraceFormula.CyclicScalarPresentationFactors
import Langlands.TraceFormula.CuspidalLocalSphericalCharacter
import Langlands.Automorphic.GeneralLinearFormClassUnitaryCentralCharacter
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.CuspidalAdmissible.Existence

/-!
# Cuspidal presentations of the ordinary summands of a cyclic scalar spectrum

For fixed scalar cuspidal spectra `D` of `GL_{r+1}` over `K` and factored spectra `C` on them
(module `Langlands.TraceFormula.CyclicScalarFactoredSpectra`),
`CyclicScalarLowerSummandPackageStatement` chooses, for every ordinary summand `Q` of `D`, a
cuspidal operator realization whose `L²` form classes span a dense subspace of `Q`, a spectral
presentation of it with irreducible admissible local components at every finite place, and
records: its central character is unitary, different summands give inequivalent realizations,
the ordinary traces of the lower factor of `C` at `Q` are those of the presented local
components, and at every place outside the exceptional set of the presentation there is a
character `χ` of the spherical Hecke algebra such that every spherical function `h` acts on the
presented local component by the scalar `χ h` times the action of the characteristic function of
the integral subgroup (`HasSphericalScalar`), and the same scalar `χ h` relates the ordinary
traces of the lower factor of `C` at `Q` on the pullbacks of the two tests. The measures `mF`,
`mL` at the infinite places are arbitrary and `C` is supplied. It is proved here as
`cyclicScalarLowerSummandPackage`. See the paired Markdown.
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
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uV
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance lowerSummandBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerSummandBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerSummandMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerSummandMatrixBorel {R : Type*} [CommRing R]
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

private local instance lowerSummandBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerSummandWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerSummandWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerSummandWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerSummandBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerSummandWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerSummandWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerSummandWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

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
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K α (.inr v)

private local instance lowerSummandMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerSummandMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerSummandBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerSummandBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerSummandUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance lowerSummandUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance lowerSummandUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance lowerSummandUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance lowerSummandUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance lowerSummandUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance lowerSummandWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (lowerSummandUpperMatrixLC K L r v)

private local instance lowerSummandWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := lowerSummandUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerSummandBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerSummandWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance lowerSummandBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerSummandWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance lowerSummandRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance lowerSummandContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance lowerSummandSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance lowerSummandFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance lowerSummandRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance lowerSummandLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
section Lower

variable [CompactSpace (AdeleQuotient K)]

private local instance lowerSummandBaseMatrixLC (v : Vf) :
    LocallyCompactSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.1
private local instance lowerSummandBaseMatrixTD (v : Vf) :
    TotallyDisconnectedSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.2.1
private local instance lowerSummandBaseMatrixT2 (v : Vf) : T2Space (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).1

open Langlands.Correspondence Langlands.Unramified in
open scoped ComplexConjugate in
/-- **Presented cuspidal realizations of the ordinary summands.** In the context of fixed
scalar cuspidal spectra `D` and factored spectra `C` on them, with the adele quotient of `K`
compact, there are, for every ordinary summand `Q : D.ordinary`, a cuspidal operator
realization `R Q` of `GL_{r+1}` over `K`, a spectral presentation `P Q` of it with factors in
universe `u`, and a linear map `Φ Q` from the space of `R Q` to the cuspidal space `SF`, such
that:

* every vector `f` has `L²` class `Φ Q f` (`IsGeneralLinearFormClass`), and the closure of the
  range of `Φ Q` is `Q`;
* the local component of `P Q` at every finite place is irreducible and admissible;
* `R Q` has a unitary central character, and `Q ↦ (R Q).isoClass` is injective;
* at every finite place `v`, for every test `f` on `GL_{r+1}(K_v)`, the ordinary trace of the
  lower factor `(C.lower Q).ρ v` on the pullback `baseSpectralFiniteTest K n v f`, for
  `baseSpectralFiniteHaar`, is the trace of the local component of `P Q` at `v` on `f`, for
  `finiteIntegralHaar`;
* at every finite place `p` outside the exceptional set of `P Q` there is a character `χ` of the
  spherical Hecke algebra of `GL_{r+1}(K_p)` that is the Satake character at the eigenvalues of
  `P Q`, satisfies `‖χ h‖ ≤ ∫ ‖h‖` and `χ (star h) = conj (χ h)`, acts on the local component
  of `P Q` at `p` as in `HasSphericalScalar`, and satisfies, for all tests `t` with the values
  of `h` and `u` with the values of the characteristic function of `GL_{r+1}(𝒪_p)`,
  `tr (C.lower Q).ρ p (t) = χ h * tr (C.lower Q).ρ p (u)` on the pulled-back tests. -/
def CyclicScalarLowerSummandPackageStatement : Prop :=
  ∃ (R : D.ordinary → CuspidalOperatorRealization K r)
    (P : ∀ Q : D.ordinary, CuspidalSpectralPresentation.{u, u} (R Q))
    (Φ : ∀ Q : D.ordinary, (R Q).Space →ₗ[ℂ] SF),
    (∀ (Q : D.ordinary) (f : (R Q).Space),
      IsGeneralLinearFormClass K r Z zF (Φ Q f).val ((R Q).realization.toContinuous f)) ∧
    (∀ Q : D.ordinary, (LinearMap.range (Φ Q)).topologicalClosure = Q.val) ∧
    (∀ (Q : D.ordinary) (v : Vf),
      ((P Q).localComponent v).IsIrreducible ∧ ((P Q).localComponent v).IsAdmissible) ∧
    (∀ Q : D.ordinary,
      Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (R Q)) ∧
    Function.Injective (fun Q : D.ordinary => (R Q).isoClass) ∧
    (∀ (Q : D.ordinary) (v : Vf) (hπ : IsAdmissible ((P Q).localComponent v).representation)
        (f : SchwartzBruhat (FiniteLocalGL K n v)),
      Character.distribution (μF v) ((C.lower Q).ρ v) ((C.lower Q).admissible v)
          (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((P Q).localComponent v).representation
          hπ f) ∧
    ∀ (Q : D.ordinary) (p : Vf) (hp : p ∉ (P Q).spectralSystem.exceptional),
      ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
        IsSatakeCharacter (CompletionPadic.padicField p) r
          ((P Q).spectralSystem.eigenvalues p hp) χ ∧
        (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p) r)) ∧
        (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          χ (star h) = conj (χ h)) ∧
        (∀ h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          HasSphericalScalar ((P Q).localComponent p).representation
            (FiniteAdelicGL.localIntegral K n p : Set (FiniteLocalGL K n p))
            (fun g => h g) (χ h)) ∧
        ∀ (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r)
          (t u : SchwartzBruhat (FiniteLocalGL K n p)), (∀ g, t g = h g) →
          (∀ g, u g = (FiniteAdelicGL.localIntegral K n p : Set (FiniteLocalGL K n p)).indicator
            (fun _ => (1 : ℂ)) g) →
          Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
              (baseSpectralFiniteTest K n p t) =
            χ h * Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
              (baseSpectralFiniteTest K n p u)

omit [NumberField L] [FiniteDimensional K L] in
/-- Two cuspidal realizations with the same realization have the same vector functions. -/
private theorem exists_toContinuous_eq {R R' : CuspidalOperatorRealization K r}
    (h : R.realization = R'.realization) (f : R.Space) :
    ∃ f' : R'.Space, R'.realization.toContinuous f' = R.realization.toContinuous f := by
  obtain ⟨S, hS₁, hS₂⟩ := R
  obtain ⟨S', hS₁', hS₂'⟩ := R'
  change S = S' at h
  subst h
  exact ⟨f, rfl⟩

omit [NumberField L] [FiniteDimensional K L] in
/-- Two summand maps whose realizations agree have the same range: the `L²` class of a vector
is determined by its function. -/
private theorem range_le_of_realization_eq {R R' : CuspidalOperatorRealization K r}
    (h : R.realization = R'.realization) (Φ : R.Space →ₗ[ℂ] SF) (Φ' : R'.Space →ₗ[ℂ] SF)
    (hΦ : ∀ f : R.Space, IsGeneralLinearFormClass K r Z zF (Φ f).val
      (R.realization.toContinuous f))
    (hΦ' : ∀ f : R'.Space, IsGeneralLinearFormClass K r Z zF (Φ' f).val
      (R'.realization.toContinuous f)) :
    LinearMap.range Φ ≤ LinearMap.range Φ' := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨f', hf'⟩ := exists_toContinuous_eq K r h f
  obtain ⟨h₁, hp₁, ha₁⟩ := hΦ f
  obtain ⟨h₂, hp₂, ha₂⟩ := hΦ' f'
  have hh : h₂ = h₁ := by
    apply positiveQuotientContinuousPullback_injective K G Z zF
    apply (continuousGeneralLinearEquiv K n).injective
    rw [hp₁, hp₂, hf']
  subst hh
  exact ⟨f', Subtype.ext (MeasureTheory.Lp.ext (ha₂.trans ha₁.symm))⟩

/-- The realizations come from `generalLinearCuspidalSummandRealization`, the presentations
from an irreducible admissible finite slice, the unitary central characters from the descent
to the positive quotient, the injectivity from multiplicity one, the trace identity from
`cyclicScalarLowerPresentationFactor` and the characters from
`cuspidalLocalSphericalCharacter`. -/
theorem cyclicScalarLowerSummandPackage :
    CyclicScalarLowerSummandPackageStatement K L r σ mF mL D C := by
  classical
  choose R Φ hΦ using fun Q : D.ordinary =>
    generalLinearCuspidalSummandRealization K r parabolicDynamic Z zF hiF PUnit zIso hcF Q.val
      (D.ordinary_irreducible Q.val Q.2)
  choose P hP using fun Q : D.ordinary =>
    (cuspidalIrreducibleAdmissibleFiniteSliceExistence K r (R Q)).elim fun A hA =>
      (R Q).exists_presentation_of_finiteSlice A hA.1 hA.2
  have hU : ∀ Q : D.ordinary,
      Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (R Q) :=
    fun Q => hasUnitaryCentralCharacter_of_isGeneralLinearFormClass (R Q)
      (fun f => (Φ Q f).val) (hΦ Q).1
  have hle : ∀ Q : D.ordinary, LinearMap.range (Φ Q) ≤ Q.val := fun Q =>
    (hΦ Q).2 ▸ Submodule.le_topologicalClosure _
  have hTrace : ∀ (Q : D.ordinary) (v : Vf)
      (hπ : IsAdmissible ((P Q).localComponent v).representation)
      (f : SchwartzBruhat (FiniteLocalGL K n v)),
      Character.distribution (μF v) ((C.lower Q).ρ v) ((C.lower Q).admissible v)
          (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((P Q).localComponent v).representation
          hπ f := fun Q v hπ f =>
    cyclicScalarLowerPresentationFactor K L r σ mF mL D C Q (R Q) (P Q) (Φ Q) v (hΦ Q).1
      (hle Q) (hP Q v).1 hπ f
  refine ⟨R, P, Φ, fun Q => (hΦ Q).1, fun Q => (hΦ Q).2, hP, hU, ?_, hTrace, ?_⟩
  · intro Q₁ Q₂ hiso
    have hEq : (R Q₁).realization = (R Q₂).realization :=
      cuspidalOperatorMultiplicityOne K r (R Q₁) (R Q₂)
        (((R Q₁).isoClass_eq_iff (R Q₂)).mp hiso)
    apply Subtype.ext
    rw [← (hΦ Q₁).2, ← (hΦ Q₂).2,
      le_antisymm (range_le_of_realization_eq K r hEq (Φ Q₁) (Φ Q₂) (hΦ Q₁).1 (hΦ Q₂).1)
        (range_le_of_realization_eq K r hEq.symm (Φ Q₂) (Φ Q₁) (hΦ Q₂).1 (hΦ Q₁).1)]
  · intro Q p hp
    exact (cuspidalLocalSphericalCharacter.{u, u} (R Q) (P Q) p hp).elim fun χ hχ =>
      ⟨χ, hχ.1, (hχ.2.1 (hU Q)).1, (hχ.2.1 (hU Q)).2, hχ.2.2, fun h t u ht hu => by
        rw [hTrace Q p (hP Q p).2 t, hTrace Q p (hP Q p).2 u, ← twistedDistribution_one]
        exact ((hχ.2.2 h).scaling (finiteIntegralHaar K n p) (finiteIntegralHaar_self K n p)
          t u ht hu).2 (hP Q p).2 1⟩

end Lower

end Langlands.TraceFormula
