import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.WeilSpectralSphericalCharacter

/-!
# Spherical characters of the summands of factored cyclic scalar spectra

For factored cyclic scalar spectra `C : CyclicScalarFactoredSpectra K L r σ mF mL D`, this module
computes the local traces of the summand factors on spherical tests at every finite place `p` of
`K`. For a fixed upper summand, the twisted trace of the upper factor at `p`, against the
intertwiner of the twist factor, on the pullback to the finite Weil scheme points of a tensor
product of spherical functions of the completions of `L` above `p`; for an ordinary summand, the
trace of the lower factor at `p` on the pullback to the base scheme points of a spherical function
of the completion of `K` at `p`. When the trace on the characteristic function of the integral
subgroup is nonzero, each such trace is that trace times the values of algebra characters of the
spherical Hecke algebras, which are bounded by the `L¹` norm and compatible with the star
operation; when it is zero, all these traces vanish.

The section `Generic` proves this for an arbitrary irreducible admissible unitarizable
representation (`weilSpectralTwistedSphericalCharacter`, `baseSpectralUnitSphericalCharacter`),
after identifying the spherical test of the unit with the characteristic function of the integral
subgroup (`weilSpectralSphericalTest_one`, `baseSpectralSphericalTest_one`). The rest of the module
repeats the private instance and notation header of
`Langlands.TraceFormula.CyclicScalarFactoredSpectra` and states the result for the factors of `C` (`CyclicScalarSummandSphericalCharacterStatement`).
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
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

section Generic

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (r : ℕ) (p : Langlands.Global.FinitePlace K)

private local instance summandSphericalGenericBaseAffine (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance summandSphericalGenericBaseSmooth (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance summandSphericalGenericWeilAffine :
    IsAffine (cyclicWeilGroup K L (r + 1)).X.left := by
  let : IsAffineHom (cyclicWeilGroup K L (r + 1)).X.hom :=
    (cyclicWeilGroup_isConnectedReductive K L r).isAffineHom
  exact isAffine_of_isAffineHom (cyclicWeilGroup K L (r + 1)).X.hom
private local instance summandSphericalGenericMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance summandSphericalGenericMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩
private local instance summandSphericalGenericFactorLC (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (w : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n
private local instance summandSphericalGenericFactorT2 (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (w : Langlands.Global.FinitePlace F) :
    T2Space (GeneralLinear n (w.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n
private local instance summandSphericalGenericFactorTD (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (w : Langlands.Global.FinitePlace F) :
    TotallyDisconnectedSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel w
  let := FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n
private local instance summandSphericalGenericWeilLC :
    LocallyCompactSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
private local instance summandSphericalGenericWeilTD :
    TotallyDisconnectedSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.symm.totallyDisconnectedSpace
private local instance summandSphericalGenericWeilT2 :
    T2Space (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)) :=
  (weilSpectralProductCoordinates K L r p).toHomeomorph.symm.t2Space
private local instance summandSphericalGenericBaseLC :
    LocallyCompactSpace (PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)) :=
  (localMatrixHomeomorph K (r + 1) p).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
private local instance summandSphericalGenericBaseTD :
    TotallyDisconnectedSpace (PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)) :=
  (localMatrixHomeomorph K (r + 1) p).toHomeomorph.symm.totallyDisconnectedSpace
private local instance summandSphericalGenericBaseT2 :
    T2Space (PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)) :=
  (localMatrixHomeomorph K (r + 1) p).toHomeomorph.symm.t2Space
private local instance summandSphericalGenericWeilHaar :
    (weilSpectralFiniteHaar K L (r + 1) p).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) p
private local instance summandSphericalGenericBaseHaar :
    (baseSpectralFiniteHaar K (r + 1) p).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K (r + 1) p

/-- The spherical test of the family of units is the characteristic function of the integral
subgroup of the finite Weil scheme points. -/
theorem weilSpectralSphericalTest_one :
    weilSpectralSphericalTest K L r p (fun _ => 1) =
      TestFunction.characteristic (weilSpectralIntegralSubgroup K L (r + 1) p).isClopen
        (isCompact_localIntegralSubgroup K L (r + 1) p) := by
  ext x
  have h := congrArg (fun c => HeckeAlgebra.toTestFunction (weilSpectralFiniteHaar K L (r + 1) p)
    (HeckeAlgebra.Corner.toHeckeAlgebra (weilSpectralFiniteHaar K L (r + 1) p)
      (weilSpectralIntegralSubgroup K L (r + 1) p) (isCompact_weilSpectralIntegralSubgroup K L r p)
      c) x) (weilSpectralSphericalCorner_one K L r p)
  refine h.trans ?_
  change HeckeAlgebra.normalizedIndicator (weilSpectralFiniteHaar K L (r + 1) p)
    (weilSpectralIntegralSubgroup K L (r + 1) p)
    (isCompact_weilSpectralIntegralSubgroup K L r p) x = _
  rw [HeckeAlgebra.normalizedIndicator_apply, TestFunction.characteristic_apply, measureReal_def,
    weilSpectralFiniteHaar_self]
  simp

/-- The spherical test of the unit is the characteristic function of the integral subgroup of
the base scheme points. -/
theorem baseSpectralSphericalTest_one :
    baseSpectralSphericalTest K r p 1 =
      TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
        (isCompact_glIntegralSubgroup K (r + 1) p) := by
  ext x
  have h := congrArg (fun c => HeckeAlgebra.toTestFunction (baseSpectralFiniteHaar K (r + 1) p)
    (HeckeAlgebra.Corner.toHeckeAlgebra (baseSpectralFiniteHaar K (r + 1) p)
      (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)
      c) x) (map_one (baseSpectralSphericalCorner K r p))
  refine h.trans ?_
  change HeckeAlgebra.normalizedIndicator (baseSpectralFiniteHaar K (r + 1) p)
    (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p) x = _
  rw [HeckeAlgebra.normalizedIndicator_apply, TestFunction.characteristic_apply, measureReal_def,
    baseSpectralFiniteHaar_self]
  simp

open scoped ComplexConjugate in
/-- Twisted spherical characters of an irreducible admissible unitarizable representation of the
finite Weil scheme points at `p`, for an intertwiner with its twist by an automorphism preserving
the integral subgroup: if the twisted trace of the characteristic function of the integral
subgroup is nonzero, the twisted trace of the pulled-back tensor product of spherical tests is
that trace times a product of spherical characters; if it is zero, all these twisted traces
vanish. -/
theorem weilSpectralTwistedSphericalCharacter {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)) V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hu : IsUnitarizable ρ)
    (α : MulAut (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)))
    (hα : ∀ g, α g ∈ weilSpectralIntegralSubgroup K L (r + 1) p ↔
      g ∈ weilSpectralIntegralSubgroup K L (r + 1) p)
    (A : ρ.Equiv (ρ.comp α.toMonoidHom)) :
    (twistedDistribution (weilSpectralFiniteHaar K L (r + 1) p) ρ hρ A.toLinearMap
        (TestFunction.characteristic (weilSpectralIntegralSubgroup K L (r + 1) p).isClopen
          (isCompact_localIntegralSubgroup K L (r + 1) p)) ≠ 0 →
      ∃ χ : ∀ q : FinitePlacesAbove L p,
          SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r →ₐ[ℂ] ℂ,
        (∀ h : ∀ q : FinitePlacesAbove L p,
            SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r,
          twistedDistribution (weilSpectralFiniteHaar K L (r + 1) p) ρ hρ A.toLinearMap
              (weilSpectralFiniteTest K L r p
                (TestFunction.pullback (finiteTensorGLCoordinates K L p (r + 1)).toHomeomorph
                  (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
            twistedDistribution (weilSpectralFiniteHaar K L (r + 1) p) ρ hρ A.toLinearMap
                (TestFunction.characteristic (weilSpectralIntegralSubgroup K L (r + 1) p).isClopen
                  (isCompact_localIntegralSubgroup K L (r + 1) p)) *
              ∏ q, χ q (h q)) ∧
        (∀ (q : FinitePlacesAbove L p)
            (h : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r),
          ‖χ q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (FiniteExtension.towerPadicField p q.1) r)) ∧
        ∀ (q : FinitePlacesAbove L p)
          (h : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r),
          χ q (star h) = conj (χ q h)) ∧
    (twistedDistribution (weilSpectralFiniteHaar K L (r + 1) p) ρ hρ A.toLinearMap
        (TestFunction.characteristic (weilSpectralIntegralSubgroup K L (r + 1) p).isClopen
          (isCompact_localIntegralSubgroup K L (r + 1) p)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p,
          SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r,
        twistedDistribution (weilSpectralFiniteHaar K L (r + 1) p) ρ hρ A.toLinearMap
          (weilSpectralFiniteTest K L r p
            (TestFunction.pullback (finiteTensorGLCoordinates K L p (r + 1)).toHomeomorph
              (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0) := by
  have h1 := weilSpectralSphericalTest_one K L r p
  have hs := fun h => (weilSpectralSphericalTest_eq_weilSpectralFiniteTest K L r p h).symm
  by_cases hfix : fixedVectors ρ (weilSpectralIntegralSubgroup K L (r + 1) p).toSubgroup = ⊥
  · have hz := fun h =>
      twistedDistribution_weilSpectralSphericalTest_eq_zero K L r p ρ hρ hfix A.toLinearMap h
    refine ⟨fun hne => absurd ?_ hne, fun _ h => ?_⟩
    · rw [← h1]
      exact hz _
    · rw [hs]
      exact hz h
  · obtain ⟨χ, -, hb, hst, htw⟩ := weilSpectralSphericalCharacter K L r p ρ hρ hirr hu hfix
    obtain ⟨hne, hratio⟩ := htw α A hα
    rw [h1] at hne hratio
    refine ⟨fun _ => ⟨χ, fun h => ?_, hb, hst⟩, fun h0 => absurd h0 hne⟩
    rw [hs]
    exact hratio h

open scoped ComplexConjugate in
/-- Spherical characters of an irreducible admissible unitarizable representation of the base
scheme points at `p`: if the trace of the characteristic function of the integral subgroup is
nonzero, the trace of the pulled-back spherical test of `x` is that trace times `χ x` for an
algebra character `χ`; if it is zero, all these traces vanish. -/
theorem baseSpectralUnitSphericalCharacter {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)) V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hu : IsUnitarizable ρ) :
    (Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
        (TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
          (isCompact_glIntegralSubgroup K (r + 1) p)) ≠ 0 →
      ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
        (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
              (baseSpectralFiniteTest K (r + 1) p (finiteSphericalTest p r x)) =
            Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
                (TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
                  (isCompact_glIntegralSubgroup K (r + 1) p)) * χ x) ∧
        (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          ‖χ x‖ ≤ ∫ g, ‖x g‖ ∂(sphericalHaar (CompletionPadic.padicField p) r)) ∧
        ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          χ (star x) = conj (χ x)) ∧
    (Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
        (TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
          (isCompact_glIntegralSubgroup K (r + 1) p)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
        Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
          (baseSpectralFiniteTest K (r + 1) p (finiteSphericalTest p r x)) = 0) := by
  have h1 := baseSpectralSphericalTest_one K r p
  have hs := fun x => (baseSpectralSphericalTest_eq_baseSpectralFiniteTest K r p x).symm
  by_cases hfix : fixedVectors ρ (baseSpectralIntegralSubgroup K (r + 1) p).toSubgroup = ⊥
  · have hz := distribution_baseSpectralSphericalTest_eq_zero K r p ρ hρ hfix
    refine ⟨fun hne => absurd ?_ hne, fun _ x => ?_⟩
    · rw [← h1]
      exact hz 1
    · rw [hs]
      exact hz x
  · obtain ⟨χ, hd, hb, hst⟩ := baseSpectralSphericalCharacter K r p ρ hρ hirr hu hfix
    have hone : Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
        (TestFunction.characteristic (baseSpectralIntegralSubgroup K (r + 1) p).isClopen
          (isCompact_glIntegralSubgroup K (r + 1) p)) = 1 := by
      rw [← h1, hd, map_one]
    refine ⟨fun _ => ⟨χ, fun x => ?_, hb, hst⟩, fun h0 => absurd (hone ▸ h0) one_ne_zero⟩
    rw [hs, hd, hone, one_mul]

end Generic

private local instance summandSphericalBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance summandSphericalBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance summandSphericalMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance summandSphericalMatrixBorel {R : Type*} [CommRing R]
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

private local instance summandSphericalBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance summandSphericalWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance summandSphericalWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance summandSphericalWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance summandSphericalBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance summandSphericalWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem summandSphericalWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => summandSphericalWeilCentral K L r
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

private local instance summandSphericalMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance summandSphericalMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance summandSphericalBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance summandSphericalBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance summandSphericalUpperAlgebra (v : Vf) : Algebra Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance summandSphericalUpperModuleTopology (v : Vf) : IsModuleTopology Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance summandSphericalUpperModuleFinite (v : Vf) : Module.Finite Fv[v] Ev[v] :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance summandSphericalUpperMatrixT2 (v : Vf) : T2Space (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv[v] Ev[v] n
private local instance summandSphericalUpperMatrixLC (v : Vf) : LocallyCompactSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv[v] Ev[v] n
private local instance summandSphericalUpperMatrixTD (v : Vf) : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv[v] Ev[v] n

private local instance summandSphericalWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) :=
  (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (summandSphericalUpperMatrixLC K L r v)

private local instance summandSphericalWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev[v] :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev[v]) := summandSphericalUpperMatrixTD K L r v
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance summandSphericalBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance summandSphericalWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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

private local instance summandSphericalBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance summandSphericalWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

private local instance summandSphericalRationalGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (RationalInvariantFunctions F k) := Submodule.addCommGroup _
private local instance summandSphericalContinuousGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (ContinuousRationalFunctions F k) := Submodule.addCommGroup _
private local instance summandSphericalSmoothGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F k) := Submodule.addCommGroup _
private local instance summandSphericalFormsGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) : AddCommGroup (AutomorphicForms F k) := Submodule.addCommGroup _
private local instance summandSphericalRealizationGroup (F : Type u) [Field F] [NumberField F]
    (k : ℕ) (R : OperatorRealization F k) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance summandSphericalLocalGroup {F : Type u} [Field F] [NumberField F]
    {k : ℕ} {v : Langlands.Global.FinitePlace F} (R : LocalRealization F k v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)

open scoped ComplexConjugate in
/-- Spherical characters of the summand factors of factored cyclic scalar spectra at every finite
place `p`. For a fixed upper summand `Q`, if the twisted trace of the upper factor at `p` (twisted
by the intertwiner of the twist factor) on the characteristic function of the integral subgroup of
the finite Weil scheme points is nonzero, there are algebra characters `χ q` of the spherical Hecke
algebras of the completions of `L` at the places `q` above `p`, bounded by the `L¹` norm for
`sphericalHaar` and compatible with the star operation, such that the twisted trace on the
pulled-back tensor product of spherical tests is that trace times `∏ q, χ q (h q)`; if it is zero,
all these twisted traces vanish. For an ordinary summand `Q` the same holds for the ordinary trace
of the lower factor at `p`, the characteristic function of the integral subgroup of the base scheme
points and the pulled-back spherical tests of `GL_(r+1)` over the completion of `K` at `p`. -/
def CyclicScalarSummandSphericalCharacterStatement : Prop :=
  (∀ (Q : Fixed) (p : Vf),
    (twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
        ((C.twist Q).A p).toLinearMap
        (TestFunction.characteristic (weilSpectralIntegralSubgroup K L n p).isClopen
          (isCompact_localIntegralSubgroup K L n p)) ≠ 0 →
      ∃ χ : ∀ q : FinitePlacesAbove L p,
          SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r →ₐ[ℂ] ℂ,
        (∀ h : ∀ q : FinitePlacesAbove L p,
            SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r,
          twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
              ((C.twist Q).A p).toLinearMap
              (weilSpectralFiniteTest K L r p
                (TestFunction.pullback (finiteTensorGLCoordinates K L p n).toHomeomorph
                  (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) =
            twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
                ((C.twist Q).A p).toLinearMap
                (TestFunction.characteristic (weilSpectralIntegralSubgroup K L n p).isClopen
                  (isCompact_localIntegralSubgroup K L n p)) *
              ∏ q, χ q (h q)) ∧
        (∀ (q : FinitePlacesAbove L p)
            (h : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r),
          ‖χ q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (FiniteExtension.towerPadicField p q.1) r)) ∧
        ∀ (q : FinitePlacesAbove L p)
          (h : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r),
          χ q (star h) = conj (χ q h)) ∧
    (twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
        ((C.twist Q).A p).toLinearMap
        (TestFunction.characteristic (weilSpectralIntegralSubgroup K L n p).isClopen
          (isCompact_localIntegralSubgroup K L n p)) = 0 →
      ∀ h : ∀ q : FinitePlacesAbove L p,
          SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q.1) r,
        twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p)
          ((C.twist Q).A p).toLinearMap
          (weilSpectralFiniteTest K L r p
            (TestFunction.pullback (finiteTensorGLCoordinates K L p n).toHomeomorph
              (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))) = 0)) ∧
  ∀ (Q : D.ordinary) (p : Vf),
    (Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
        (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
          (isCompact_glIntegralSubgroup K n p)) ≠ 0 →
      ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
        (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
              (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) =
            Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
                (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
                  (isCompact_glIntegralSubgroup K n p)) * χ x) ∧
        (∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          ‖χ x‖ ≤ ∫ g, ‖x g‖ ∂(sphericalHaar (CompletionPadic.padicField p) r)) ∧
        ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
          χ (star x) = conj (χ x)) ∧
    (Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
        (TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
          (isCompact_glIntegralSubgroup K n p)) = 0 →
      ∀ x : SphericalHeckeAlgebra (CompletionPadic.padicField p) r,
        Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p)
          (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = 0)

/-- The summand factors of factored cyclic scalar spectra have spherical characters at every
finite place, in the form of `CyclicScalarSummandSphericalCharacterStatement`. -/
theorem cyclicScalarSummandSphericalCharacter :
    CyclicScalarSummandSphericalCharacterStatement K L r σ mF mL D C :=
  ⟨fun Q p => weilSpectralTwistedSphericalCharacter K L r p ((C.upper Q).ρ p)
      ((C.upper Q).admissible p) ((C.upper Q).irreducible p)
      (RestrictedCuspidalTraceFactors.isUnitarizable _ _ _ _ _ _ _ _ _ _ (C.upper Q) p)
      (θ p).toMulEquiv (unitGalois_placeAut_mem_weilSpectralIntegralSubgroup K L r p σ)
      ((C.twist Q).A p),
    fun Q p => baseSpectralUnitSphericalCharacter K r p ((C.lower Q).ρ p)
      ((C.lower Q).admissible p) ((C.lower Q).irreducible p)
      (RestrictedCuspidalTraceFactors.isUnitarizable _ _ _ _ _ _ _ _ _ _ (C.lower Q) p)⟩

end Langlands.TraceFormula
