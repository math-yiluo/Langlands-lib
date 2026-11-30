import Langlands.TraceFormula.CyclicScalarLowerSummandPackage
import Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters
import Langlands.Automorphic.CuspidalPresentationUniverse

/-!
# Cuspidal presentations of the ordinary summands in an arbitrary carrier universe

For fixed scalar cuspidal spectra `D` of `GL_{r+1}` over `K` and factored spectra `C` on them
(module `Langlands.TraceFormula.CyclicScalarFactoredSpectra`),
`CyclicScalarLowerSummandPresentationsStatement.{u, uV}` chooses, for every ordinary summand `Q`
of `D`, a cuspidal operator realization `S Q` and a spectral presentation of it whose local
factors live in an arbitrary universe `uV`, and records: different summands give inequivalent
realizations, every central character is unitary, the local components are irreducible and
admissible at every finite place, the ordinary traces of the lower factor of `C` at `Q` are those
of the presented local components, and, at every place `p` outside the exceptional set of the
presentation, every character `χ` of the spherical Hecke algebra by which the ordinary traces of
the lower factor at `p` on the spherical tests are the trace on the characteristic function of
the integral subgroup times `χ` (this trace being nonzero) is the Satake character of the
presented eigenvalues at `p`. The measures `mF`, `mL` at the infinite places are arbitrary and
`C` is supplied. It is proved here as `cyclicScalarLowerSummandPresentations`, from the
presentations with factors in universe `u` of
`Langlands.TraceFormula.CyclicScalarLowerSummandPackage`, transported to universe `uV` by
`CuspidalSpectralPresentation.exists_small`. The module repeats the instance and notation header
of `Langlands.TraceFormula.CyclicScalarLowerSummandPackage`. See the paired Markdown.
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

private local instance lowerPresentationsBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerPresentationsBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerPresentationsMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerPresentationsMatrixBorel {R : Type*} [CommRing R]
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

private local instance lowerPresentationsBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerPresentationsWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerPresentationsWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerPresentationsWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerPresentationsBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerPresentationsWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerPresentationsWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerPresentationsWeilCentral K L r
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

private local instance lowerPresentationsMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerPresentationsMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerPresentationsBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerPresentationsBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerPresentationsUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance lowerPresentationsUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance lowerPresentationsUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance lowerPresentationsUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance lowerPresentationsUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance lowerPresentationsUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance lowerPresentationsWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (lowerPresentationsUpperMatrixLC K L r v)

private local instance lowerPresentationsWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := lowerPresentationsUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerPresentationsBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerPresentationsWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance lowerPresentationsBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerPresentationsWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance lowerPresentationsRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance lowerPresentationsContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance lowerPresentationsSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance lowerPresentationsFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance lowerPresentationsRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance lowerPresentationsLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
section Lower

variable [CompactSpace (AdeleQuotient K)]

private local instance lowerPresentationsBaseMatrixLC (v : Vf) :
    LocallyCompactSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.1
private local instance lowerPresentationsBaseMatrixTD (v : Vf) :
    TotallyDisconnectedSpace (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).2.2.1
private local instance lowerPresentationsBaseMatrixT2 (v : Vf) : T2Space (FiniteLocalGL K n v) :=
  (FiniteAdelicGL.localGL_flathTopology v r).1

open Langlands.Correspondence Langlands.Unramified in
/-- **Presentations of the ordinary summands in an arbitrary universe.** In the context of fixed
scalar cuspidal spectra `D` and factored spectra `C` on them, with the adele quotient of `K`
compact, there are, for every ordinary summand `Q : D.ordinary`, a cuspidal operator realization
`S Q` of `GL_{r+1}` over `K` and a spectral presentation `P Q` of it with local factors in
universe `uV`, such that:

* `Q ↦ (S Q).isoClass` is injective, and every `S Q` has a unitary central character;
* the local component of `P Q` at every finite place is irreducible and admissible;
* at every finite place `v`, for every test `f` on `GL_{r+1}(K_v)`, the ordinary trace of the
  lower factor `(C.lower Q).ρ v` on the pullback `baseSpectralFiniteTest K n v f`, for the
  measure `baseSpectralFiniteHaar K n v`, is the trace of the local component of `P Q` at `v` on
  `f` for `finiteIntegralHaar K n v`;
* at every finite place `p` outside the exceptional set of `P Q`, for every character `χ` of the
  spherical Hecke algebra of `GL_{r+1}(K_p)`: if the ordinary trace `t₁` of `(C.lower Q).ρ p` on
  the characteristic function of the integral subgroup is nonzero and the ordinary trace of
  `(C.lower Q).ρ p` on the pullback of the spherical test of every `x` is `t₁ * χ x`, then `χ` is
  the Satake character of the eigenvalues of `P Q` at `p` (`IsSatakeCharacter`). -/
def CyclicScalarLowerSummandPresentationsStatement : Prop :=
  ∃ (S : D.ordinary → CuspidalOperatorRealization K r)
    (P : ∀ Q : D.ordinary, CuspidalSpectralPresentation.{u, uV} (S Q)),
    Function.Injective (fun Q : D.ordinary => (S Q).isoClass) ∧
    (∀ Q : D.ordinary,
      Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S Q)) ∧
    (∀ (Q : D.ordinary) (v : Vf),
      ((P Q).localComponent v).IsIrreducible ∧ ((P Q).localComponent v).IsAdmissible) ∧
    (∀ (Q : D.ordinary) (v : Vf) (hπ : IsAdmissible ((P Q).localComponent v).representation)
        (f : SchwartzBruhat (FiniteLocalGL K n v)),
      Character.distribution (μF v) ((C.lower Q).ρ v) ((C.lower Q).admissible v)
          (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((P Q).localComponent v).representation
          hπ f) ∧
    ∀ (Q : D.ordinary) (p : Vf) (hp : p ∉ (P Q).spectralSystem.exceptional)
      (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ),
      Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
          (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
            (isCompact_glIntegralSubgroup K n p)) ≠ 0 →
      (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
        Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
            (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) =
          Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
              (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
                (isCompact_glIntegralSubgroup K n p)) * χ x) →
      IsSatakeCharacter (CompletionPadic.padicField p) r ((P Q).spectralSystem.eigenvalues p hp) χ

open Langlands.Correspondence Langlands.Unramified in
/-- The realizations, the injectivity and the unitary central characters come from
`cyclicScalarLowerSummandPackage`; its presentations are transported to universe `uV` by
`CuspidalSpectralPresentation.exists_small`; the trace identity for the transported presentation
comes from `cyclicScalarLowerPresentationFactor`; and the Satake label comes from the character
of `cuspidalLocalSphericalCharacter` for the transported presentation, which agrees with `χ` by
cancelling the nonzero trace of the characteristic function of the integral subgroup. -/
theorem cyclicScalarLowerSummandPresentations :
    CyclicScalarLowerSummandPresentationsStatement.{u, uV} K L r σ mF mL D C := by
  classical
  obtain ⟨R, P₀, Φ, hΦ, hcl, hP₀, hU, hinj, -, -⟩ :=
    cyclicScalarLowerSummandPackage K L r σ mF mL D C
  choose P hP using fun Q : D.ordinary =>
    CuspidalSpectralPresentation.exists_small.{u, u, uV} (P₀ Q) (hP₀ Q)
  have hle : ∀ Q : D.ordinary, LinearMap.range (Φ Q) ≤ Q.val := fun Q =>
    (hcl Q) ▸ Submodule.le_topologicalClosure _
  have hTrace : ∀ (Q : D.ordinary) (v : Vf)
      (hπ : IsAdmissible ((P Q).localComponent v).representation)
      (f : SchwartzBruhat (FiniteLocalGL K n v)),
      Character.distribution (μF v) ((C.lower Q).ρ v) ((C.lower Q).admissible v)
          (baseSpectralFiniteTest K n v f) =
        Character.distribution (finiteIntegralHaar K n v) ((P Q).localComponent v).representation
          hπ f := fun Q v hπ f =>
    cyclicScalarLowerPresentationFactor K L r σ mF mL D C Q (R Q) (P Q) (Φ Q) v (hΦ Q)
      (hle Q) (hP Q v).1 hπ f
  refine ⟨R, P, hinj, hU, hP, hTrace, fun Q p hp χ hne hχ => ?_⟩
  obtain ⟨χ', hsat, -, hsc⟩ := cuspidalLocalSphericalCharacter.{u, uV} (R Q) (P Q) p hp
  have key : ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
      Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
          (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) =
        χ' x * Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
          (baseSpectralFiniteTest K n p (TestFunction.subgroupIndicator
            (FiniteAdelicGL.localIntegral K n p) (FiniteAdelicGL.isCompact_localIntegral K n p))) :=
    fun x => by
      rw [hTrace Q p (hP Q p).2, hTrace Q p (hP Q p).2, ← twistedDistribution_one]
      exact ((hsc x).scaling (finiteIntegralHaar K n p) (finiteIntegralHaar_self K n p)
        (finiteSphericalTest p r x) (TestFunction.subgroupIndicator
          (FiniteAdelicGL.localIntegral K n p) (FiniteAdelicGL.isCompact_localIntegral K n p))
        (fun _ => rfl) (fun _ => rfl)).2 (hP Q p).2 1
  have hone : Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
      (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
        (isCompact_glIntegralSubgroup K n p)) =
      Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
        (baseSpectralFiniteTest K n p (TestFunction.subgroupIndicator
          (FiniteAdelicGL.localIntegral K n p) (FiniteAdelicGL.isCompact_localIntegral K n p))) := by
    rw [← baseSpectralSphericalTest_one K r p,
      baseSpectralSphericalTest_eq_baseSpectralFiniteTest K r p 1, key 1, map_one, one_mul]
  have hχχ : χ = χ' := AlgHom.ext fun x =>
    mul_left_cancel₀ hne ((hχ x).symm.trans ((key x).trans (by rw [hone, mul_comm])))
  exact hχχ ▸ hsat

end Lower

end Langlands.TraceFormula
