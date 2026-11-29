import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyStatement
import Langlands.Global.AdelicIwasawaAssembly

/-! # Finite integral subgroups and normalizations for the cuspidal factorization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.GlobalizationTensor
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000

private local instance spectralFiniteGLAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance spectralFiniteGLSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance spectralFiniteMatrixMeasurable {R : Type u} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance spectralFiniteMatrixBorel {R : Type u} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩
private local instance spectralFiniteSchemeMeasurable (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (p : Langlands.Global.FinitePlace K) :
    MeasurableSpace (PlaceGroupPoints K G (.inr p)) := borel _
private local instance spectralFiniteSchemeBorel (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (p : Langlands.Global.FinitePlace K) :
    BorelSpace (PlaceGroupPoints K G (.inr p)) := ⟨rfl⟩

variable (K : Type u) [Field K] [NumberField K]

section Base

variable (n : ℕ)

local notation "G" => cyclicBaseGroup K n

/-- The actual compact open integral subgroup on the base finite scheme group. -/
def baseSpectralIntegralSubgroup (v : Langlands.Global.FinitePlace K) :
    OpenSubgroup (PlaceGroupPoints K G (.inr v)) :=
  ⟨glIntegralSubgroup K n v, isOpen_glIntegralSubgroup K n v⟩

/-- Scheme-local Haar pulled back from the integral-volume-one matrix Haar. -/
def baseSpectralFiniteHaar (v : Langlands.Global.FinitePlace K) :
    Measure (PlaceGroupPoints K G (.inr v)) :=
  (finiteIntegralHaar K n v).map (localGLHomeomorph K n (.inr v)).symm

theorem baseSpectralFiniteHaar_isHaar (v : Langlands.Global.FinitePlace K) :
    (baseSpectralFiniteHaar K n v).IsHaarMeasure :=
  (localGLHomeomorph K n (.inr v)).symm.isHaarMeasure_map (finiteIntegralHaar K n v)

theorem baseSpectralFiniteHaar_self (v : Langlands.Global.FinitePlace K) :
    baseSpectralFiniteHaar K n v (baseSpectralIntegralSubgroup K n v) = 1 := by
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* FiniteLocalGL K n v :=
    localGLHomeomorph K n (.inr v)
  change (finiteIntegralHaar K n v).map c.symm (glIntegralSubgroup K n v) = 1
  have hm : Measurable (c.symm : FiniteLocalGL K n v → PlaceGroupPoints K G (.inr v)) :=
    c.symm.continuous.measurable
  rw [Measure.map_apply hm (isOpen_glIntegralSubgroup K n v).measurableSet]
  have h : c.symm ⁻¹' (glIntegralSubgroup K n v : Set _) =
      (FiniteAdelicGL.localIntegral K n v : Set (FiniteLocalGL K n v)) := by
    ext x
    change c (c.symm x) ∈ FiniteAdelicGL.localIntegral K n v ↔ x ∈ FiniteAdelicGL.localIntegral K n v
    rw [c.apply_symm_apply]
  rw [h]
  exact finiteIntegralHaar_self K n v

/-- An ordinary adelic point has integral coordinates at almost every finite place. -/
theorem eventually_baseSpectralIntegral (x : AdelicGroupPoints K G) :
    ∀ᶠ v : Langlands.Global.FinitePlace K in Filter.cofinite,
      atPlace K G (.inr v) x ∈ baseSpectralIntegralSubgroup K n v := by
  filter_upwards [FiniteAdelicGL.eventually_localIntegral K n
    (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x))] with v hv
  let z : FiniteLocalGL K n v := localGLHomeomorph K n (.inr v) (atPlace K G (.inr v) x)
  have he : finiteComponent K n v (GeneralLinearGroupPoints.adelicHomeomorph K n x) = z :=
    finiteComponent_adelicHomeomorph K n v x
  change z ∈ FiniteAdelicGL.localIntegral K n v
  exact he ▸ hv

end Base

section Weil

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] (n : ℕ)

local notation "W" => cyclicWeilGroup K L n

/-- The compact open integral subgroup of the Weil group's actual finite scheme group. -/
def weilSpectralIntegralSubgroup (v : Langlands.Global.FinitePlace K) :
    OpenSubgroup (PlaceGroupPoints K W (.inr v)) :=
  ⟨localIntegralSubgroup K L n v, isOpen_localIntegralSubgroup K L n v⟩

/-- Scheme-local Weil Haar pulled back from the product of matrix measures at the
extension places. -/
def weilSpectralFiniteHaar (v : Langlands.Global.FinitePlace K) :
    Measure (PlaceGroupPoints K W (.inr v)) :=
  (finiteWeilProductHaar K L n v).map (localPointsHomeomorph K L n (.inr v)).symm

theorem weilSpectralFiniteHaar_isHaar (v : Langlands.Global.FinitePlace K) :
    (weilSpectralFiniteHaar K L n v).IsHaarMeasure :=
  (localPointsHomeomorph K L n (.inr v)).symm.isHaarMeasure_map (finiteWeilProductHaar K L n v)

theorem weilSpectralFiniteHaar_self (v : Langlands.Global.FinitePlace K) :
    weilSpectralFiniteHaar K L n v (weilSpectralIntegralSubgroup K L n v) = 1 := by
  let c := localPointsHomeomorph K L n (.inr v)
  change (finiteWeilProductHaar K L n v).map c.symm (localIntegralSubgroup K L n v) = 1
  have hm : Measurable (c.symm : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) →
      PlaceGroupPoints K W (.inr v)) := c.symm.continuous.measurable
  rw [Measure.map_apply hm (isOpen_localIntegralSubgroup K L n v).measurableSet]
  have h : c.symm ⁻¹' (localIntegralSubgroup K L n v : Set _) =
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) : Set _) := by
    ext x
    change c (c.symm x) ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) ↔
      x ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)
    rw [c.apply_symm_apply]
  rw [h]
  exact finiteWeilProductHaar_self K L n v

/-- In the Weil model, only finitely many base places can lie under a nonintegral
coordinate of the actual upper adelic point. -/
theorem eventually_weilSpectralIntegral (x : AdelicGroupPoints K W) :
    ∀ᶠ v : Langlands.Global.FinitePlace K in Filter.cofinite,
      atPlace K W (.inr v) x ∈ weilSpectralIntegralSubgroup K L n v := by
  let a := AdelicGL.finite L n (cyclicWeilAdelicMap K L n x)
  have hb : {w | FiniteAdelicGL.localProjection L n w a ∉ FiniteAdelicGL.localIntegral L n w}.Finite :=
    Filter.eventually_cofinite.mp (FiniteAdelicGL.eventually_localIntegral L n a)
  let p : Langlands.Global.FinitePlace L → Langlands.Global.FinitePlace K := fun w => w.under (𝓞 K)
  have hp : ∀ᶠ v in Filter.cofinite, v ∉ p ''
      {w | FiniteAdelicGL.localProjection L n w a ∉ FiniteAdelicGL.localIntegral L n w} :=
    (hb.image p).eventually_cofinite_notMem
  filter_upwards [hp] with v hv
  change atPlace K W (.inr v) x ∈ localIntegralFamily K L n (.inr v)
  apply (cyclicWeilAdelicMap_mem_localIntegral_iff K L n v x).mpr
  intro w
  by_contra h
  exact hv ⟨w.1, h, finitePlacesAbove_under v w⟩

/-- The canonical spherical finite data meet the compactness, uniform integrality,
adelic membership, and Haar normalization requirements of restricted factorization.
Uniform integrality of the upper family is supplied by its independent theorem. -/
def CyclicFiniteSpectralDataStatement : Prop :=
  GeneralLinearIntegralFamilyTopologyStatement.{u} →
    IsUniformlyIntegral K (cyclicBaseGroup K n)
      (extendFinite K (cyclicBaseGroup K n) fun v => (baseSpectralIntegralSubgroup K n v).toSubgroup) ∧
    IsUniformlyIntegral K W (extendFinite K W fun v => (weilSpectralIntegralSubgroup K L n v).toSubgroup) ∧
    (∀ v, IsCompact (baseSpectralIntegralSubgroup K n v : Set (PlaceGroupPoints K (cyclicBaseGroup K n) (.inr v)))) ∧
    (∀ v, IsCompact (weilSpectralIntegralSubgroup K L n v : Set (PlaceGroupPoints K W (.inr v)))) ∧
    (∀ x, ∀ᶠ v in Filter.cofinite,
      atPlace K (cyclicBaseGroup K n) (.inr v) x ∈ baseSpectralIntegralSubgroup K n v) ∧
    (∀ x, ∀ᶠ v in Filter.cofinite, atPlace K W (.inr v) x ∈ weilSpectralIntegralSubgroup K L n v) ∧
    (∀ v, (baseSpectralFiniteHaar K n v).IsHaarMeasure ∧
      baseSpectralFiniteHaar K n v (baseSpectralIntegralSubgroup K n v) = 1) ∧
    ∀ v, (weilSpectralFiniteHaar K L n v).IsHaarMeasure ∧
      weilSpectralFiniteHaar K L n v (weilSpectralIntegralSubgroup K L n v) = 1

theorem cyclicFiniteSpectralData : CyclicFiniteSpectralDataStatement K L n := by
  intro hIntegral
  refine ⟨?_, ?_, isCompact_glIntegralSubgroup K n, isCompact_localIntegralSubgroup K L n,
    eventually_baseSpectralIntegral K n, eventually_weilSpectralIntegral K L n,
    fun v => ⟨baseSpectralFiniteHaar_isHaar K n v, baseSpectralFiniteHaar_self K n v⟩,
    fun v => ⟨weilSpectralFiniteHaar_isHaar K L n v, weilSpectralFiniteHaar_self K L n v⟩⟩
  · exact isUniformlyIntegral_glIntegralFamily K n
  · exact (hIntegral K L n).1

end Weil

end Langlands.TraceFormula
