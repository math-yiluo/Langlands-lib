import Langlands.TraceFormula.SphericalCornerCompletionCoordinates
import Langlands.TraceFormula.CyclicFiniteSpectralData
import Langlands.BaseChange.SphericalCornerCharacter
import Langlands.BaseChange.UnramifiedBaseChangeAdjoint
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport
import Langlands.TraceFormula.RestrictedCuspidalTraceFactors
import Langlands.TraceFormula.IsotypicTrace.OccurrenceClosure
import Langlands.TraceFormula.CyclicRestrictedSpectralTest
import Langlands.TraceFormula.LocalUnramifiedSphericalTests

/-! # Spherical characters on the corners of the base finite scheme groups -/

noncomputable section

open MeasureTheory NumberField IsDedekindDomain
open Langlands.Hecke Langlands.Unramified Langlands.Global Langlands.HarmonicAnalysis
open Langlands.BaseChange
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency false

private local instance baseSpectralGLAffine (K : Type u) [Field K] (n : ℕ) :
    AlgebraicGeometry.IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance baseSpectralGLSmooth (K : Type u) [Field K] (n : ℕ) :
    AlgebraicGeometry.Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

section General

/-- The pushforward of an inversion-invariant measure along a measurable group
isomorphism is inversion invariant. -/
theorem isInvInvariant_map_mulEquiv {G M : Type*} [Group G] [Group M]
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableInv G] [MeasurableInv M]
    (d : G ≃* M) (hd : Measurable d) (ν : Measure G) [ν.IsInvInvariant] :
    (ν.map d).IsInvInvariant := by
  constructor
  rw [Measure.inv_def, Measure.map_map measurable_inv hd]
  have h : (Inv.inv ∘ (d : G → M)) = (d : G → M) ∘ Inv.inv :=
    funext fun x => (map_inv d x).symm
  rw [h, ← Measure.map_map hd measurable_inv, Measure.map_inv_eq_self]

/-- The inner product of a complex inner product space is an invariant positive form for an
action by norm-preserving bounded operators, read as an algebraic representation. -/
def isometricInvariantPositiveForm {Gv : Type*} [Group Gv] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (σ : Gv →* (E →L[ℂ] E)) (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) :
    InvariantPositiveForm (IsotypicTrace.toRepresentation σ) where
  toInnerProductCore := InnerProductSpace.toCore
  invariant g v w := LinearIsometry.inner_map_map ⟨(σ g).toLinearMap, hσ g⟩ v w

/-- An irreducible representation with a nonzero equivariant linear map into an action by
norm-preserving bounded operators on a complex inner product space is unitarizable. -/
theorem isUnitarizable_of_isometric_occurrence {Gv : Type*} [Group Gv] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (σ : Gv →* (E →L[ℂ] E))
    (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gv V) (hirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] E) (hj0 : j ≠ 0)
    (hj : ∀ g x, j (ρ g x) = σ g (j x)) : IsUnitarizable ρ :=
  ⟨(isometricInvariantPositiveForm σ hσ).comap
    (LinearMap.intertwiningMap_of_isIntertwiningMap ρ (IsotypicTrace.toRepresentation σ) j hj)
    (IsotypicTrace.injective_of_isIrreducible σ ρ hirr j hj hj0)⟩

variable {p : ℕ} [Fact p.Prime] (P : PadicField.{u} p) (r : ℕ)

/-- A Haar measure on `GL_(r+1)(P)`, for a topology equal to the canonical one, giving the
spherical subgroup mass one, is inversion invariant. -/
theorem isInvInvariant_of_sphericalCoordinates
    [τ : TopologicalSpace (GeneralLinear (r + 1) P.Carrier)]
    [IsTopologicalGroup (GeneralLinear (r + 1) P.Carrier)]
    [LocallyCompactSpace (GeneralLinear (r + 1) P.Carrier)]
    [SecondCountableTopology (GeneralLinear (r + 1) P.Carrier)]
    [m : MeasurableSpace (GeneralLinear (r + 1) P.Carrier)]
    [hm : BorelSpace (GeneralLinear (r + 1) P.Carrier)]
    (ν : Measure (GeneralLinear (r + 1) P.Carrier)) [ν.IsHaarMeasure]
    (U : OpenSubgroup (GeneralLinear (r + 1) P.Carrier))
    (hτ : τ = P.canonicalGeneralLinearTopology (r + 1))
    (hUS : U.toSubgroup = Correspondence.sphericalSubgroup P r) (hν : ν U = 1) :
    ν.IsInvInvariant := by
  subst hτ
  let _ : TopologicalSpace (GeneralLinear (r + 1) P.Carrier) :=
    P.canonicalGeneralLinearTopology (r + 1)
  obtain rfl : m = heckeGeneralLinearMeasurable P (r + 1) := hm.measurable_eq
  let _ : MeasurableSpace (GeneralLinear (r + 1) P.Carrier) :=
    heckeGeneralLinearMeasurable P (r + 1)
  obtain rfl : U = sphericalOpenSubgroup P r := OpenSubgroup.toSubgroup_injective hUS
  have hpres := measurePreserving_of_volume_one
    (ContinuousMulEquiv.refl (GeneralLinear (r + 1) P.Carrier)) ν (sphericalHaar P r)
    (sphericalOpenSubgroup P r) (sphericalOpenSubgroup P r) (fun _ => Iff.rfl) hν
    (sphericalHaar_self P r)
  obtain rfl : ν = sphericalHaar P r := by
    have h := hpres.map_eq
    rwa [show ((ContinuousMulEquiv.refl (GeneralLinear (r + 1) P.Carrier) :
      GeneralLinear (r + 1) P.Carrier → GeneralLinear (r + 1) P.Carrier)) = id from rfl,
      Measure.map_id] at h
  exact sphericalHaar_isInvInvariant P r

end General

section Base

variable (K : Type u) [Field K] [NumberField K] (r : ℕ) (p : Global.FinitePlace K)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "d" => localMatrixHomeomorph K (r + 1) p

private local instance baseSpectralSchemeMeasurable :
    MeasurableSpace (PlaceGroupPoints K G (.inr p)) := borel _
private local instance baseSpectralSchemeBorel :
    BorelSpace (PlaceGroupPoints K G (.inr p)) := ⟨rfl⟩

private local instance baseSpectralCompletionLC :
    LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := by
  let := Global.FiniteCompletion.valuativeRel p
  let := Global.FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)

private local instance baseSpectralCompletionSC :
    SecondCountableTopology (GeneralLinear (r + 1) (p.adicCompletion K)) := by
  let := Global.FiniteCompletion.valuativeRel p
  let := Global.FiniteCompletion.isNonarchimedeanLocalField p
  exact LocalFieldTopology.generalLinear_secondCountableTopology (p.adicCompletion K) (r + 1)

private local instance baseSpectralSchemeLC :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr p)) :=
  (d).toHomeomorph.locallyCompactSpace_iff.mpr (baseSpectralCompletionLC K r p)

private local instance baseSpectralSchemeTD :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr p)) := by
  let := Global.FiniteCompletion.valuativeRel p
  let := Global.FiniteCompletion.isNonarchimedeanLocalField p
  let : TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
  exact (d).toHomeomorph.symm.totallyDisconnectedSpace

private local instance baseSpectralSchemeT2 : T2Space (PlaceGroupPoints K G (.inr p)) := by
  let := Global.FiniteCompletion.valuativeRel p
  let := Global.FiniteCompletion.isNonarchimedeanLocalField p
  let : T2Space (GeneralLinear (r + 1) (p.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
  exact (d).toHomeomorph.symm.t2Space

private local instance baseSpectralFiniteHaar_isHaar' :
    (baseSpectralFiniteHaar K (r + 1) p).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K (r + 1) p

/-- The integral subgroup of the base scheme group at a finite place is compact. -/
theorem isCompact_baseSpectralIntegralSubgroup :
    IsCompact (baseSpectralIntegralSubgroup K (r + 1) p : Set (PlaceGroupPoints K G (.inr p))) :=
  (d).toHomeomorph.isCompact_preimage.mpr
    (FiniteAdelicGL.isCompact_localIntegral K (r + 1) p)

/-- The scheme coordinates carry `baseSpectralFiniteHaar` to `finiteIntegralHaar`. -/
theorem baseSpectralFiniteHaar_measurePreserving :
    MeasurePreserving d (baseSpectralFiniteHaar K (r + 1) p) (finiteIntegralHaar K (r + 1) p) := by
  refine ⟨(d).continuous.measurable, ?_⟩
  change ((finiteIntegralHaar K (r + 1) p).map (d).symm).map d = _
  have h1 : Measurable
      (d : PlaceGroupPoints K G (.inr p) → GeneralLinear (r + 1) (p.adicCompletion K)) :=
    (d).continuous.measurable
  have h2 : Measurable
      ((d).symm : GeneralLinear (r + 1) (p.adicCompletion K) → PlaceGroupPoints K G (.inr p)) :=
    (d).symm.continuous.measurable
  rw [Measure.map_map h1 h2]
  have h : ((d : PlaceGroupPoints K G (.inr p) → GeneralLinear (r + 1) (p.adicCompletion K)) ∘
      (d).symm) = id := funext fun x => (d).apply_symm_apply x
  rw [h, Measure.map_id]

/-- `finiteIntegralHaar` is inversion invariant. -/
theorem finiteIntegralHaar_isInvInvariant :
    (finiteIntegralHaar K (r + 1) p).IsInvInvariant :=
  isInvInvariant_of_sphericalCoordinates (CompletionPadic.padicField p) r
    (finiteIntegralHaar K (r + 1) p) (FiniteAdelicGL.localIntegral K (r + 1) p)
    (FiniteAdelicGL.localGL_topology_eq K p (r + 1))
    (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K p r)
    (finiteIntegralHaar_self K (r + 1) p)

/-- `baseSpectralFiniteHaar` is inversion invariant. -/
theorem baseSpectralFiniteHaar_isInvInvariant :
    (baseSpectralFiniteHaar K (r + 1) p).IsInvInvariant := by
  let := finiteIntegralHaar_isInvInvariant K r p
  exact isInvInvariant_map_mulEquiv (d).symm.toMulEquiv (d).symm.continuous.measurable
    (finiteIntegralHaar K (r + 1) p)

/-- The spherical Hecke algebra of `K_p` read on the corner of the base scheme group
`PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)` for `baseSpectralFiniteHaar`
and `baseSpectralIntegralSubgroup`, through the scheme coordinates `localMatrixHomeomorph`. -/
def baseSpectralSphericalCorner :
    SphericalHeckeAlgebra (CompletionPadic.padicField p) r ≃ₐ[ℂ]
    HeckeAlgebra.Corner (baseSpectralFiniteHaar K (r + 1) p)
      (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p) :=
  (Classical.choose (exists_sphericalCornerBaseCoordinates K p r)).trans
    (cornerCoordinateEquiv d (baseSpectralFiniteHaar K (r + 1) p)
      (finiteIntegralHaar K (r + 1) p) (baseSpectralIntegralSubgroup K (r + 1) p)
      (FiniteAdelicGL.localIntegral K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)
      (FiniteAdelicGL.isCompact_localIntegral K (r + 1) p) (fun _ => Iff.rfl)
      (baseSpectralFiniteHaar_measurePreserving K r p))

@[simp]
theorem baseSpectralSphericalCorner_apply
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r)
    (x : PlaceGroupPoints K G (.inr p)) :
    baseSpectralSphericalCorner K r p h x = h (d x) :=
  (Classical.choose_spec (exists_sphericalCornerBaseCoordinates K p r)).1 h (d x)

theorem baseSpectralSphericalCorner_star
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    baseSpectralSphericalCorner K r p (star h) = star (baseSpectralSphericalCorner K r p h) := by
  simp only [baseSpectralSphericalCorner, AlgEquiv.trans_apply]
  rw [(Classical.choose_spec (exists_sphericalCornerBaseCoordinates K p r)).2.1 h,
    cornerCoordinateEquiv_star]

theorem integral_norm_baseSpectralSphericalCorner
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    (∫ x, ‖baseSpectralSphericalCorner K r p h x‖ ∂(baseSpectralFiniteHaar K (r + 1) p)) =
      ∫ y, ‖h y‖ ∂(sphericalHaar (CompletionPadic.padicField p) r) := by
  simp only [baseSpectralSphericalCorner, AlgEquiv.trans_apply]
  rw [integral_norm_cornerCoordinateEquiv,
    (Classical.choose_spec (exists_sphericalCornerBaseCoordinates K p r)).2.2 h]

/-- The corner of the base scheme group is commutative. -/
theorem baseSpectralSphericalCorner_mul_comm
    (f g : HeckeAlgebra.Corner (baseSpectralFiniteHaar K (r + 1) p)
      (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)) :
    f * g = g * f := by
  obtain ⟨a, rfl⟩ := (baseSpectralSphericalCorner K r p).surjective f
  obtain ⟨b, rfl⟩ := (baseSpectralSphericalCorner K r p).surjective g
  rw [← map_mul, ← map_mul, sphericalHeckeAlgebra_mul_comm]

/-- The test function on the base scheme group of a spherical function of `K_p`, read in the
scheme coordinates. -/
def baseSpectralSphericalTest (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    SchwartzBruhat (PlaceGroupPoints K G (.inr p)) :=
  HeckeAlgebra.toTestFunction (baseSpectralFiniteHaar K (r + 1) p)
    (HeckeAlgebra.Corner.toHeckeAlgebra (baseSpectralFiniteHaar K (r + 1) p)
      (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)
      (baseSpectralSphericalCorner K r p h))

@[simp]
theorem baseSpectralSphericalTest_apply
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r)
    (x : PlaceGroupPoints K G (.inr p)) :
    baseSpectralSphericalTest K r p h x = h (d x) :=
  baseSpectralSphericalCorner_apply K r p h x

/-- The spherical test is the pullback `baseSpectralFiniteTest` to the scheme points of the
spherical test `finiteSphericalTest` of the completion. -/
theorem baseSpectralSphericalTest_eq_baseSpectralFiniteTest
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    baseSpectralSphericalTest K r p h =
      baseSpectralFiniteTest K (r + 1) p (finiteSphericalTest p r h) := by
  ext x
  rw [baseSpectralSphericalTest_apply]
  rfl

section Character

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (PlaceGroupPoints K G (.inr p)) V) (hρ : IsAdmissible ρ)

/-- Without nonzero vectors fixed by the integral subgroup, the character vanishes on every
spherical test. -/
theorem distribution_baseSpectralSphericalTest_eq_zero
    (h0 : fixedVectors ρ (baseSpectralIntegralSubgroup K (r + 1) p).toSubgroup = ⊥)
    (h : SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
      (baseSpectralSphericalTest K r p h) = 0 := by
  have hr := Hecke.integratedAction_range_le_fixedVectors (baseSpectralFiniteHaar K (r + 1) p)
    ρ hρ.1 (baseSpectralSphericalCorner K r p h).property
  rw [h0, le_bot_iff, LinearMap.range_eq_bot] at hr
  have hz : Character.finiteRankIntegratedAction (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
      (baseSpectralSphericalTest K r p h) = 0 := Subtype.ext hr
  rw [Character.distribution_apply, hz, map_zero]

/-- An irreducible admissible unitarizable representation of the base scheme group at `p` with
a nonzero vector fixed by the integral subgroup has a spherical character: an algebra
character `χ` of the spherical Hecke algebra of `K_p` computing the ordinary character on every
spherical test, bounded by the `L¹` norm for `sphericalHaar`, and compatible with the star. -/
def BaseSpectralSphericalCharacterStatement : Prop :=
  ρ.IsIrreducible → IsUnitarizable ρ →
  fixedVectors ρ (baseSpectralIntegralSubgroup K (r + 1) p).toSubgroup ≠ ⊥ →
  ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
    (∀ h, Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ
      (baseSpectralSphericalTest K r p h) = χ h) ∧
    (∀ h, ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar (CompletionPadic.padicField p) r)) ∧
    ∀ h, χ (star h) = starRingEnd ℂ (χ h)

theorem baseSpectralSphericalCharacter : BaseSpectralSphericalCharacterStatement K r p ρ hρ := by
  intro hirr ⟨b⟩ hfix
  let := baseSpectralFiniteHaar_isInvInvariant K r p
  obtain ⟨χ, -, hdist, hbound, hstar, -⟩ := sphericalCornerCharacter
    (baseSpectralFiniteHaar K (r + 1) p) (baseSpectralIntegralSubgroup K (r + 1) p)
    (isCompact_baseSpectralIntegralSubgroup K r p) ρ hρ
    (baseSpectralSphericalCorner_mul_comm K r p) hirr hfix b
  refine ⟨χ.comp (baseSpectralSphericalCorner K r p).toAlgHom, fun h => hdist _, fun h => ?_,
    fun h => ?_⟩
  · have hb := hbound (baseSpectralSphericalCorner K r p h)
    rwa [show (fun g => ‖(HeckeAlgebra.toTestFunction (baseSpectralFiniteHaar K (r + 1) p)
        (HeckeAlgebra.Corner.toHeckeAlgebra (baseSpectralFiniteHaar K (r + 1) p)
          (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)
          (baseSpectralSphericalCorner K r p h))) g‖) =
        fun g => ‖baseSpectralSphericalCorner K r p h g‖ from rfl,
      integral_norm_baseSpectralSphericalCorner] at hb
  · obtain ⟨f', hf', hχ⟩ := hstar (baseSpectralSphericalCorner K r p h)
    have hf'' : f' = baseSpectralSphericalCorner K r p (star h) := by
      rw [baseSpectralSphericalCorner_star]
      apply HeckeAlgebra.Corner.toHeckeAlgebra_injective (baseSpectralFiniteHaar K (r + 1) p)
        (baseSpectralIntegralSubgroup K (r + 1) p) (isCompact_baseSpectralIntegralSubgroup K r p)
      exact (HeckeAlgebra.toTestFunction (baseSpectralFiniteHaar K (r + 1) p)).injective hf'
    change χ (baseSpectralSphericalCorner K r p (star h)) =
      starRingEnd ℂ (χ (baseSpectralSphericalCorner K r p h))
    rw [← hf'', hχ]

end Character

end Base

section Factors

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  [∀ p : Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  {U : ∀ p : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {m : ∀ p : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p))}
  [∀ p, (m p).IsHaarMeasure]
  {mInf : Measure (InfiniteAdelicGroupPoints F G)}
  {ν : Measure (AdelicGroupPoints F G)}
  {P : Submodule ℂ (fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc)} [CompleteSpace P]

/-- The local factors of a cuspidal trace factorization are unitarizable: the inner product of
the cuspidal `L²` space, pulled back along a local occurrence, is an invariant positive form. -/
theorem RestrictedCuspidalTraceFactors.isUnitarizable
    (C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P)
    (p : Global.FinitePlace F) : IsUnitarizable (C.ρ p) := by
  obtain ⟨j, hj0, -, hj⟩ := C.localOccurrence p
  exact isUnitarizable_of_isometric_occurrence
    ((fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc).comp (ofPlace F G (.inr p)))
    (fun g x => norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc _ x)
    (C.ρ p) (C.irreducible p) j hj0 hj

end Factors

end Langlands.TraceFormula
