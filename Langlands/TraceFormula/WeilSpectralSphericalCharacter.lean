import Langlands.TraceFormula.BaseSpectralSphericalCharacter
import Langlands.Representation.Hecke.FiniteProductCorner
import Langlands.TraceFormula.LocalIntegralProduct
import Langlands.TraceFormula.AdelicAutFactors

/-! # Spherical characters on the corners of the finite Weil scheme groups

For a finite extension `L/K` of number fields and a finite place `p` of `K`, the scheme points
of the Weil restriction of `GL_(r+1)` at `p` are identified with the product of the groups
`GL_(r+1)(L_q)` over the places `q` of `L` above `p`. This module transports the commutative
spherical Hecke algebras of the completions `L_q` to the Hecke corner of these scheme points
for `weilSpectralFiniteHaar` and `weilSpectralIntegralSubgroup`, and proves that an
irreducible admissible unitarizable representation with a nonzero fixed vector has one
spherical character at each `q`, computing its ordinary and twisted characters on tensor
products of spherical functions. -/

noncomputable section

open MeasureTheory NumberField IsDedekindDomain
open Langlands.Hecke Langlands.Unramified Langlands.Global Langlands.HarmonicAnalysis
open Langlands.BaseChange Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance weilSphericalFactorLC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Global.FinitePlace F) : LocallyCompactSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Global.FiniteCompletion.valuativeRel w
  let := Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion F) n

private local instance weilSphericalFactorSC (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Global.FinitePlace F) :
    SecondCountableTopology (GeneralLinear n (w.adicCompletion F)) := by
  let := Global.FiniteCompletion.valuativeRel w
  let := Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_secondCountableTopology (w.adicCompletion F) n

private local instance weilSphericalFactorT2 (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Global.FinitePlace F) : T2Space (GeneralLinear n (w.adicCompletion F)) := by
  let := Global.FiniteCompletion.valuativeRel w
  let := Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_t2Space (w.adicCompletion F) n

private local instance weilSphericalFactorTD (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (w : Global.FinitePlace F) :
    TotallyDisconnectedSpace (GeneralLinear n (w.adicCompletion F)) := by
  let := Global.FiniteCompletion.valuativeRel w
  let := Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion F) n

private local instance weilSphericalFactorSigmaFinite (F : Type u) [Field F] [NumberField F]
    (n : ℕ) (w : Global.FinitePlace F) : SigmaFinite (finiteIntegralHaar F n w) := by
  let := Global.FiniteCompletion.valuativeRel w
  let := Global.FiniteCompletion.isNonarchimedeanLocalField w
  let := LocalFieldTopology.generalLinear_sigmaCompactSpace (w.adicCompletion F) n
  infer_instance

private local instance weilSphericalFactorInv (F : Type u) [Field F] [NumberField F] (r : ℕ)
    (w : Global.FinitePlace F) : (finiteIntegralHaar F (r + 1) w).IsInvInvariant :=
  finiteIntegralHaar_isInvInvariant F r w

section Weil

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (r : ℕ) (p : Global.FinitePlace K)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Q" => FinitePlacesAbove L p
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L (r + 1) p
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L (r + 1) p
set_option hygiene false in
local notation "μQ" => fun q : FinitePlacesAbove L p => finiteIntegralHaar L (r + 1) q.1
set_option hygiene false in
local notation "UQ" => fun q : FinitePlacesAbove L p => FiniteAdelicGL.localIntegral L (r + 1) q.1
set_option hygiene false in
local notation "hUQ" => fun q : FinitePlacesAbove L p =>
  FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1
set_option hygiene false in
local notation "hμQ" => fun q : FinitePlacesAbove L p => finiteIntegralHaar_self L (r + 1) q.1

private local instance weilSphericalSchemeMeasurable :
    MeasurableSpace (PlaceGroupPoints K W (.inr p)) := borel _
private local instance weilSphericalSchemeBorel :
    BorelSpace (PlaceGroupPoints K W (.inr p)) := ⟨rfl⟩

/-- The coordinates of the finite Weil scheme points at `p` in the product of the groups
`GL_(r+1)(L_q)` over the places `q` of `L` above `p`. -/
def weilSpectralProductCoordinates :
    PlaceGroupPoints K W (.inr p) ≃ₜ* (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) :=
  (localPointsHomeomorph K L (r + 1) (.inr p)).trans (finiteTensorGLCoordinates K L p (r + 1))

set_option hygiene false in
local notation "D" => weilSpectralProductCoordinates K L r p

theorem weilSpectralProductCoordinates_apply (x : PlaceGroupPoints K W (.inr p)) :
    D x = finiteTensorGLCoordinates K L p (r + 1) (localPointsHomeomorph K L (r + 1) (.inr p) x) :=
  rfl

private local instance weilSphericalSchemeLC :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance

private local instance weilSphericalSchemeTD :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.symm.totallyDisconnectedSpace

private local instance weilSphericalSchemeT2 : T2Space (PlaceGroupPoints K W (.inr p)) :=
  (D).toHomeomorph.symm.t2Space

private local instance weilSpectralFiniteHaar_isHaar' : (μE).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L (r + 1) p

omit [NumberField L] in
/-- The integral subgroup of the finite Weil scheme points is compact. -/
theorem isCompact_weilSpectralIntegralSubgroup :
    IsCompact (UE : Set (PlaceGroupPoints K W (.inr p))) :=
  isCompact_localIntegralSubgroup K L (r + 1) p

set_option hygiene false in
local notation "hUE" => isCompact_weilSpectralIntegralSubgroup K L r p

section GaloisTwist

private local instance weilSphericalBaseGLAffine (n : ℕ) :
    AlgebraicGeometry.IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance weilSphericalBaseGLSmooth (n : ℕ) :
    AlgebraicGeometry.Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

omit [NumberField L] in
/-- The cyclic Galois twist of the finite Weil scheme points at `p` preserves the integral
subgroup. -/
theorem unitGalois_placeAut_mem_weilSpectralIntegralSubgroup (σ : L ≃ₐ[K] L)
    (x : PlaceGroupPoints K W (.inr p)) :
    AdelicGroupAutomorphism.placeAut K
        (AdelicGroupAutomorphism.unitGaloisAut K L (cyclicBaseGroup K (r + 1)) σ) (.inr p) x ∈
        UE ↔ x ∈ UE :=
  unitGalois_placeAut_mem_localIntegralFamily K L (r + 1) σ (.inr p) x

end GaloisTwist

/-- A point is integral exactly when all its coordinates at the places above `p` are. -/
theorem weilSpectralProductCoordinates_mem_iff (x : PlaceGroupPoints K W (.inr p)) :
    D x ∈ piOpenSubgroup UQ ↔ x ∈ UE := by
  rw [mem_piOpenSubgroup]
  change _ ↔ localPointsHomeomorph K L (r + 1) (.inr p) x ∈
    Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L p)
  rw [mem_integralSubgroup_localIntegers_iff K L p (r + 1)]
  apply forall_congr'
  intro q
  rw [weilSpectralProductCoordinates_apply, finiteWeilMatrixCoordinates_apply]
  rfl

/-- The coordinates carry `weilSpectralFiniteHaar` to the product of the measures
`finiteIntegralHaar` at the places above `p`. -/
theorem weilSpectralFiniteHaar_measurePreserving :
    MeasurePreserving D μE (Measure.pi μQ) := by
  have hD : Measurable (D : PlaceGroupPoints K W (.inr p) →
      ∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) := (D).continuous.measurable
  have h2 : Measurable ((localPointsHomeomorph K L (r + 1) (.inr p)).symm :
      GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr p)) →
        PlaceGroupPoints K W (.inr p)) :=
    (localPointsHomeomorph K L (r + 1) (.inr p)).symm.continuous.measurable
  refine ⟨hD, ?_⟩
  change ((finiteWeilProductHaar K L (r + 1) p).map
    (localPointsHomeomorph K L (r + 1) (.inr p)).symm).map D = _
  rw [Measure.map_map hD h2]
  have h : ((D : PlaceGroupPoints K W (.inr p) →
      ∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) ∘
      (localPointsHomeomorph K L (r + 1) (.inr p)).symm) =
        finiteTensorGLCoordinates K L p (r + 1) :=
    funext fun y => by
      simp only [Function.comp_apply, weilSpectralProductCoordinates_apply,
        ContinuousMulEquiv.apply_symm_apply]
  rw [h, finiteWeilProductHaar_map]

/-- `weilSpectralFiniteHaar` is inversion invariant. -/
theorem weilSpectralFiniteHaar_isInvInvariant : (μE).IsInvInvariant := by
  have hD : Measurable (D : PlaceGroupPoints K W (.inr p) →
      ∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) := (D).continuous.measurable
  have hDs : Measurable ((D).symm : (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) →
      PlaceGroupPoints K W (.inr p)) := (D).symm.continuous.measurable
  have hmap : μE = (Measure.pi μQ).map (D).symm := by
    rw [← (weilSpectralFiniteHaar_measurePreserving K L r p).map_eq, Measure.map_map hDs hD]
    have h : (((D).symm : (∀ q : Q, GeneralLinear (r + 1) (q.1.adicCompletion L)) →
        PlaceGroupPoints K W (.inr p)) ∘ D) = id := funext fun x => (D).symm_apply_apply x
    rw [h, Measure.map_id]
  rw [hmap]
  exact isInvInvariant_map_mulEquiv (D).symm.toMulEquiv hDs (Measure.pi μQ)

/-- The spherical Hecke algebra of the `p`-adic field `L_q` read on the corner of
`GL_(r+1)(L_q)` for `finiteIntegralHaar` and the local integral subgroup. -/
def weilSpectralTowerCorner (q : Q) :
    SphericalHeckeAlgebra (towerPadicField p q.1) r ≃ₐ[ℂ]
      HeckeAlgebra.Corner (finiteIntegralHaar L (r + 1) q.1)
        (FiniteAdelicGL.localIntegral L (r + 1) q.1)
        (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1) :=
  Classical.choose (exists_sphericalCornerTowerCoordinates p q.1 r)

omit [FiniteDimensional K L] in
theorem weilSpectralTowerCorner_apply (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r)
    (x : GeneralLinear (r + 1) (q.1.adicCompletion L)) :
    weilSpectralTowerCorner K L r p q h x = h x :=
  (Classical.choose_spec (exists_sphericalCornerTowerCoordinates p q.1 r)).1 h x

omit [FiniteDimensional K L] in
theorem weilSpectralTowerCorner_star (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    weilSpectralTowerCorner K L r p q (star h) = star (weilSpectralTowerCorner K L r p q h) :=
  (Classical.choose_spec (exists_sphericalCornerTowerCoordinates p q.1 r)).2.1 h

omit [FiniteDimensional K L] in
theorem integral_norm_weilSpectralTowerCorner (q : Q)
    (h : SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    (∫ x, ‖weilSpectralTowerCorner K L r p q h x‖ ∂(finiteIntegralHaar L (r + 1) q.1)) =
      ∫ y, ‖h y‖ ∂(sphericalHaar (towerPadicField p q.1) r) :=
  (Classical.choose_spec (exists_sphericalCornerTowerCoordinates p q.1 r)).2.2 h

omit [FiniteDimensional K L] in
theorem weilSpectralTowerCorner_mul_comm (q : Q)
    (f g : HeckeAlgebra.Corner (finiteIntegralHaar L (r + 1) q.1)
      (FiniteAdelicGL.localIntegral L (r + 1) q.1)
      (FiniteAdelicGL.isCompact_localIntegral L (r + 1) q.1)) :
    f * g = g * f := by
  obtain ⟨a, rfl⟩ := (weilSpectralTowerCorner K L r p q).surjective f
  obtain ⟨b, rfl⟩ := (weilSpectralTowerCorner K L r p q).surjective g
  rw [← map_mul, ← map_mul, sphericalHeckeAlgebra_mul_comm]

/-- The corner of the product of the groups `GL_(r+1)(L_q)` is the corner of the finite Weil
scheme points, through the coordinates `weilSpectralProductCoordinates`. -/
def weilSpectralProductCorner :
    HeckeAlgebra.Corner (Measure.pi μQ) (piOpenSubgroup UQ) (isCompact_piOpenSubgroup UQ hUQ) ≃ₐ[ℂ]
      HeckeAlgebra.Corner μE UE hUE :=
  cornerCoordinateEquiv D μE (Measure.pi μQ) UE (piOpenSubgroup UQ) hUE
    (isCompact_piOpenSubgroup UQ hUQ) (weilSpectralProductCoordinates_mem_iff K L r p)
    (weilSpectralFiniteHaar_measurePreserving K L r p)

theorem integral_norm_weilSpectralProductCorner
    (f : HeckeAlgebra.Corner (Measure.pi μQ) (piOpenSubgroup UQ)
      (isCompact_piOpenSubgroup UQ hUQ)) :
    (∫ x, ‖weilSpectralProductCorner K L r p f x‖ ∂μE) = ∫ y, ‖f y‖ ∂(Measure.pi μQ) :=
  integral_norm_cornerCoordinateEquiv _ _ _ _ _ _ _ _ _ f

/-- The corner of the finite Weil scheme points is commutative. -/
theorem weilSpectralCorner_mul_comm (f g : HeckeAlgebra.Corner μE UE hUE) : f * g = g * f := by
  obtain ⟨a, rfl⟩ := (weilSpectralProductCorner K L r p).surjective f
  obtain ⟨b, rfl⟩ := (weilSpectralProductCorner K L r p).surjective g
  rw [← map_mul, ← map_mul, finiteProductCornerCommutative μQ UQ hUQ hμQ
    (fun q => weilSpectralTowerCorner_mul_comm K L r p q) a b]

/-- The corner element of a family of spherical functions at the places above `p`: the
tensor product of the functions, read in the coordinates `weilSpectralProductCoordinates`. -/
def weilSpectralSphericalCorner (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    HeckeAlgebra.Corner μE UE hUE :=
  weilSpectralProductCorner K L r p
    (cornerPiTensor μQ UQ hUQ fun q => weilSpectralTowerCorner K L r p q (h q))

theorem weilSpectralSphericalCorner_apply
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r)
    (x : PlaceGroupPoints K W (.inr p)) :
    weilSpectralSphericalCorner K L r p h x = ∏ q, h q (D x q) := by
  change (∏ q, weilSpectralTowerCorner K L r p q (h q) (D x q)) = _
  exact Finset.prod_congr rfl fun q _ => weilSpectralTowerCorner_apply K L r p q (h q) (D x q)

theorem weilSpectralSphericalCorner_one : weilSpectralSphericalCorner K L r p (fun _ => 1) = 1 := by
  have h1 : (fun q : Q => weilSpectralTowerCorner K L r p q 1) = fun _ => 1 :=
    funext fun q => map_one _
  rw [weilSpectralSphericalCorner, h1, cornerPiTensor_one μQ UQ hUQ hμQ, map_one]

/-- The test function on the finite Weil scheme points of a family of spherical functions at
the places above `p`. -/
def weilSpectralSphericalTest (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    SchwartzBruhat (PlaceGroupPoints K W (.inr p)) :=
  HeckeAlgebra.toTestFunction μE
    (HeckeAlgebra.Corner.toHeckeAlgebra μE UE hUE (weilSpectralSphericalCorner K L r p h))

@[simp]
theorem weilSpectralSphericalTest_apply
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r)
    (x : PlaceGroupPoints K W (.inr p)) :
    weilSpectralSphericalTest K L r p h x = ∏ q, h q (D x q) :=
  weilSpectralSphericalCorner_apply K L r p h x

/-- The spherical test is the pullback `weilSpectralFiniteTest` to the scheme points of the
tensor product of the spherical tests `finiteTowerSphericalTest` at the places above `p`. -/
theorem weilSpectralSphericalTest_eq_weilSpectralFiniteTest
    [AlgebraicGeometry.IsAffine (cyclicWeilGroup K L (r + 1)).X.left]
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    weilSpectralSphericalTest K L r p h =
      weilSpectralFiniteTest K L r p
        (Hecke.TestFunction.pullback (finiteTensorGLCoordinates K L p (r + 1)).toHomeomorph
          (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q))) := by
  ext x
  rw [weilSpectralSphericalTest_apply]
  rfl

section Character

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (PlaceGroupPoints K W (.inr p)) V) (hρ : IsAdmissible ρ)

/-- Without nonzero vectors fixed by the integral subgroup, every twisted character vanishes on
every spherical test. -/
theorem twistedDistribution_weilSpectralSphericalTest_eq_zero
    (h0 : fixedVectors ρ (UE).toSubgroup = ⊥) (A : Module.End ℂ V)
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    twistedDistribution μE ρ hρ A (weilSpectralSphericalTest K L r p h) = 0 := by
  have hr := Hecke.integratedAction_range_le_fixedVectors μE ρ hρ.1
    (weilSpectralSphericalCorner K L r p h).property
  rw [h0, le_bot_iff, LinearMap.range_eq_bot] at hr
  have hz :
      Character.finiteRankIntegratedAction μE ρ hρ (weilSpectralSphericalTest K L r p h) = 0 :=
    Subtype.ext hr
  have hzA : (⟨(Character.finiteRankIntegratedAction μE ρ hρ
      (weilSpectralSphericalTest K L r p h)).val.comp A,
      (Character.finiteRankIntegratedAction μE ρ hρ
        (weilSpectralSphericalTest K L r p h)).property.comp_right A⟩ : finiteRankEnd V) = 0 := by
    apply Subtype.ext
    change (Character.finiteRankIntegratedAction μE ρ hρ
      (weilSpectralSphericalTest K L r p h)).val.comp A = 0
    rw [hz]
    exact LinearMap.zero_comp A
  rw [twistedDistribution_apply, hzA, map_zero]

/-- Without nonzero vectors fixed by the integral subgroup, the character vanishes on every
spherical test. -/
theorem distribution_weilSpectralSphericalTest_eq_zero
    (h0 : fixedVectors ρ (UE).toSubgroup = ⊥)
    (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
    Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) = 0 := by
  rw [← twistedDistribution_one]
  exact twistedDistribution_weilSpectralSphericalTest_eq_zero K L r p ρ hρ h0 1 h

/-- An irreducible admissible unitarizable representation of the finite Weil scheme points at
`p` with a nonzero vector fixed by the integral subgroup has one spherical character at each
place `q` of `L` above `p`: the ordinary character on the spherical test of a family `h` is the
product of the character values, each character is bounded by the `L¹` norm for
`sphericalHaar` and compatible with the star, and for every automorphism `α` preserving the
integral subgroup and every intertwiner `A` from the representation to its twist by `α`, the
twisted character of the unit test is nonzero and the twisted character of the spherical test
of `h` is the twisted character of the unit test times the product of the character values. -/
def WeilSpectralSphericalCharacterStatement : Prop :=
  ρ.IsIrreducible → IsUnitarizable ρ → fixedVectors ρ (UE).toSubgroup ≠ ⊥ →
  ∃ χ : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ] ℂ,
    (∀ h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r,
      Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) = ∏ q, χ q (h q)) ∧
    (∀ (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r),
      ‖χ q h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (towerPadicField p q.1) r)) ∧
    (∀ (q : Q) (h : SphericalHeckeAlgebra (towerPadicField p q.1) r),
      χ q (star h) = starRingEnd ℂ (χ q h)) ∧
    ∀ (α : MulAut (PlaceGroupPoints K W (.inr p))) (A : ρ.Equiv (ρ.comp α.toMonoidHom)),
      (∀ g, α g ∈ UE ↔ g ∈ UE) →
      twistedDistribution μE ρ hρ A.toLinearMap
        (weilSpectralSphericalTest K L r p (fun _ => 1)) ≠ 0 ∧
      ∀ h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r,
        twistedDistribution μE ρ hρ A.toLinearMap (weilSpectralSphericalTest K L r p h) =
          twistedDistribution μE ρ hρ A.toLinearMap
              (weilSpectralSphericalTest K L r p (fun _ => 1)) *
            ∏ q, χ q (h q)

theorem weilSpectralSphericalCharacter : WeilSpectralSphericalCharacterStatement K L r p ρ hρ := by
  classical
  intro hirr ⟨b⟩ hfix
  let := weilSpectralFiniteHaar_isInvInvariant K L r p
  obtain ⟨χ₀, -, hdist, hbound, hstar, htw⟩ := sphericalCornerCharacter μE UE hUE ρ hρ
    (weilSpectralCorner_mul_comm K L r p) hirr hfix b
  let E := weilSpectralProductCorner K L r p
  let emb (q : Q) : SphericalHeckeAlgebra (towerPadicField p q.1) r →ₐ[ℂ]
      HeckeAlgebra.Corner μE UE hUE :=
    E.toAlgHom.comp ((cornerPiCoordinate μQ UQ hUQ hμQ q).comp
      (weilSpectralTowerCorner K L r p q).toAlgHom)
  let χ (q : Q) := χ₀.comp (emb q)
  have hprod (h : ∀ q : Q, SphericalHeckeAlgebra (towerPadicField p q.1) r) :
      χ₀ (weilSpectralSphericalCorner K L r p h) = ∏ q, χ q (h q) :=
    algHom_cornerPiTensor μQ UQ hUQ hμQ (χ₀.comp E.toAlgHom)
      (fun q => weilSpectralTowerCorner K L r p q (h q))
  refine ⟨χ, fun h => (hdist _).trans (hprod h), fun q h => ?_, fun q h => ?_, fun α A hα => ?_⟩
  · have hb := hbound (emb q h)
    have h1 : (∫ g, ‖(HeckeAlgebra.toTestFunction μE
        (HeckeAlgebra.Corner.toHeckeAlgebra μE UE hUE (emb q h))) g‖ ∂μE) =
        ∫ y, ‖h y‖ ∂(sphericalHaar (towerPadicField p q.1) r) := by
      change (∫ g, ‖weilSpectralProductCorner K L r p
        (cornerPiCoordinate μQ UQ hUQ hμQ q (weilSpectralTowerCorner K L r p q h)) g‖ ∂μE) = _
      rw [integral_norm_weilSpectralProductCorner, integral_norm_cornerPiCoordinate,
        integral_norm_weilSpectralTowerCorner]
    exact hb.trans_eq h1
  · obtain ⟨f', hf', hχ⟩ := hstar (emb q h)
    have hι : emb q (star h) = star (emb q h) := by
      change E (cornerPiCoordinate μQ UQ hUQ hμQ q (weilSpectralTowerCorner K L r p q (star h))) =
        star (E (cornerPiCoordinate μQ UQ hUQ hμQ q (weilSpectralTowerCorner K L r p q h)))
      rw [weilSpectralTowerCorner_star, cornerPiCoordinate_star]
      exact cornerCoordinateEquiv_star _ _ _ _ _ _ _ _ _ _
    have hf'' : f' = emb q (star h) := by
      rw [hι]
      apply HeckeAlgebra.Corner.toHeckeAlgebra_injective μE UE hUE
      exact (HeckeAlgebra.toTestFunction μE).injective hf'
    change χ₀ (emb q (star h)) = starRingEnd ℂ (χ₀ (emb q h))
    rw [← hf'', hχ]
  · obtain ⟨hne, hratio⟩ := htw α A hα
    have hone : weilSpectralSphericalTest K L r p (fun _ => 1) = HeckeAlgebra.toTestFunction μE
        (HeckeAlgebra.Corner.toHeckeAlgebra μE UE hUE 1) := by
      rw [weilSpectralSphericalTest, weilSpectralSphericalCorner_one]
    refine ⟨hone ▸ hne, fun h => ?_⟩
    rw [hone]
    change twistedDistribution μE ρ hρ A.toLinearMap (HeckeAlgebra.toTestFunction μE
      (HeckeAlgebra.Corner.toHeckeAlgebra μE UE hUE (weilSpectralSphericalCorner K L r p h))) = _
    rw [hratio, hprod, mul_comm]

end Character

end Weil

end Langlands.TraceFormula
