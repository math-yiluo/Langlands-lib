import Langlands.TraceFormula.GeneralLinearBaseChangeLocalMatching

/-! # Integral coset conditions at almost all finite places of an adelic norm pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange Langlands.GeneralLinearGroup Langlands.JacquetLanglands
open Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option maxRecDepth 4000

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

omit [NumberField L] in
/-- The local unit test on the Weil restriction in matrix coordinates. -/
def weilUnitTest (v : FinitePlace K) : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) → ℂ :=
  (integralSubgroup (Fin n) (localIntegers K L v) : Set _).indicator 1

/-- The local unit test on the general linear group in matrix coordinates. -/
def glUnitTest (v : FinitePlace K) : GeneralLinear n (placeCompletion K (.inr v)) → ℂ :=
  (integralSubgroup (Fin n) (placeIntegers K v) : Set _).indicator 1

omit [NumberField L] in
theorem weilUnitTest_comp (v : FinitePlace K) :
    weilUnitTest K L n v ∘ localPointsHomeomorph K L n (.inr v) =
      (localIntegralSubgroup K L n v : Set _).indicator (fun _ => (1 : ℂ)) := by
  classical
  funext p
  simp only [Function.comp_apply, weilUnitTest, Set.indicator, Pi.one_apply]
  rfl

theorem glUnitTest_comp (v : FinitePlace K) :
    glUnitTest K n v ∘ localGLHomeomorph K n (.inr v) =
      (glIntegralSubgroup K n v : Set _).indicator (fun _ => (1 : ℂ)) := by
  classical
  funext p
  simp only [Function.comp_apply, glUnitTest, Set.indicator, Pi.one_apply]
  rfl

omit [NumberField L] in
/-- The unit fundamental lemma applied to the normalized factors of adelic Haar. -/
theorem unitConcordance_of_haarFactors
    (σ : L ≃ₐ[K] L) (l : ℕ) {S : Finset (Place K)}
    (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
    (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)
    (hFL : ∀ (v : FinitePlace K), Sum.inr v ∉ S →
      ∀ (mF : Measure (GeneralLinear n (placeCompletion K (.inr v))))
        (mE : Measure (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))),
        mF.IsHaarMeasure → mE.IsHaarMeasure →
        mF (integralSubgroup (Fin n) (placeIntegers K v)) = 1 →
        mE (integralSubgroup (Fin n) (localIntegers K L v)) = 1 →
        AreConcordant (localGalois K L σ (.inr v)) l mF mE
          (weilUnitTest K L n v) (glUnitTest K n v))
    (v : FinitePlace K) (hv : Sum.inr v ∉ S) :
    AreConcordant (localGalois K L σ (.inr v)) l
      (NF.coordinateMeasure (localGLHomeomorph K n (.inr v)))
      (NE.coordinateMeasure (localPointsHomeomorph K L n (.inr v)))
      (weilUnitTest K L n v) (glUnitTest K n v) :=
  hFL v hv _ _ inferInstance inferInstance (glCoordinateMeasure_unit K n S (N := NF) v hv)
    (weilCoordinateMeasure_unit K L n S (N := NE) v hv)

variable {K L n} {σ : L ≃ₐ[K] L} {l : ℕ} {S : Finset (Place K)}
  {r : AdelicGroupPoints K Wₙ} {q : AdelicGroupPoints K GLₙ} {y : GL (Fin n) L}
  (h : AdelicNormPairLocalData K L σ l n r q y)
  (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
  (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)

set_option hygiene false in
local notation "v₀" => (Sum.inr v : Place K)

set_option hygiene false in
local notation "P" => localPointsHomeomorph K L n v₀

set_option hygiene false in
local notation "Q" => localGLHomeomorph K n v₀

set_option hygiene false in
local notation "rᵥ" => atPlace K Wₙ v₀ r

set_option hygiene false in
local notation "qᵥ" => atPlace K GLₙ v₀ q

set_option hygiene false in
local notation "U" => localIntegralSubgroup K L n v

set_option hygiene false in
local notation "V" => glIntegralSubgroup K n v

set_option hygiene false in
local notation "θᵥ" => weilPlaceTwist K L σ n v₀

set_option hygiene false in
local notation "idᵥ" => MonoidHom.id (PlaceGroupPoints K GLₙ v₀)

set_option hygiene false in
local notation "xᵥ" => Matrix.GeneralLinearGroup.map (AlgHom.toRingHom (upperRationalLocalMap K L v₀)) y

/-- Integrality with separable characteristic polynomial over the integral coefficient ring. -/
private def integralSeparable {R : Type*} [CommRing R] {m : ℕ} (O : Subring R)
    (g : GL (Fin m) R) : Prop :=
  ∃ hg : g ∈ integralSubgroup (Fin m) O,
    (integralMatrixOf O (g : Matrix (Fin m) (Fin m) R) hg.1).charpoly.Separable

omit [NumberField L] in
set_option maxHeartbeats 1200000 in
/-- The ordinary coset condition in place-group coordinates. -/
private theorem glPlace_integral_coset (v : FinitePlace K)
    (hq : integralSeparable (placeIntegers K v) (Q qᵥ)) :
    qᵥ ∈ V ∧ IsTwistedCosetCondition idᵥ qᵥ (V : Set _) := by
  obtain ⟨hq, hs⟩ := hq
  refine ⟨hq, fun g hg => ?_⟩
  have hgQ : Q (g⁻¹ * qᵥ * g) ∈ integralSubgroup (Fin n) (placeIntegers K v) := hg
  simp only [map_mul, map_inv] at hgQ
  obtain ⟨c, hc, k, hk, hck⟩ := isTwistedCosetCondition_integral (placeIntegers K v) hq hs (Q g) hgQ
  refine ⟨(Q).symm c, ?_, (Q).symm k, ?_, ?_⟩
  · rw [mem_twistedCentralizer, MonoidHom.id_apply]
    change c⁻¹ * Q qᵥ * c = Q qᵥ at hc
    apply (Q).injective
    simpa only [twistedConj_apply, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply] using hc
  · change Q ((Q).symm k) ∈ integralSubgroup (Fin n) (placeIntegers K v)
    rwa [ContinuousMulEquiv.apply_symm_apply]
  · apply (Q).injective
    simpa only [map_mul, ContinuousMulEquiv.apply_symm_apply] using hck

set_option maxHeartbeats 1200000 in
/-- The local centralizer identification carries the integral subgroups to one another. -/
theorem localCentralizerEquiv_mem_unit (v : FinitePlace K)
    (hx : xᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v))
    (c : twistedCentralizer θᵥ rᵥ) :
    ((h.centralizerEquiv v₀ c : PlaceGroupPoints K GLₙ v₀) ∈ V) ↔
      ((c : PlaceGroupPoints K Wₙ v₀) ∈ U) := by
  change Q (h.centralizerEquiv v₀ c).val ∈ integralSubgroup (Fin n) (placeIntegers K v) ↔
    P c.val ∈ integralSubgroup (Fin n) (localIntegers K L v)
  rw [← baseChange_mem_localIntegers_iff K L n v, h.baseChange_centralizerEquiv v₀ c]
  let Umat := integralSubgroup (Fin n) (localIntegers K L v)
  constructor
  · intro hc
    have hm := Umat.mul_mem (Umat.mul_mem hx hc) (Umat.inv_mem hx)
    have he : xᵥ * (xᵥ⁻¹ * P c.val * xᵥ) * xᵥ⁻¹ = P c.val := by group
    rwa [he] at hm
  · exact fun hc => Umat.mul_mem (Umat.mul_mem (Umat.inv_mem hx) hc) hx

include h in
set_option maxHeartbeats 1600000 in
/-- At a good finite place, unit concordance gives the twisted integral coset condition. -/
theorem weilPlace_coset (v : FinitePlace K) (hv : v₀ ∉ S)
    (hr : rᵥ ∈ U) (hq : qᵥ ∈ V) (hx : xᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v))
    (hcoset : IsTwistedCosetCondition idᵥ qᵥ (V : Set _))
    (hunit : AreConcordant (localGalois K L σ v₀) l (NF.coordinateMeasure Q)
      (NE.coordinateMeasure P) (weilUnitTest K L n v) (glUnitTest K n v))
    [(Measure.haar : Measure (AdelicGroupPoints K Wₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (AdelicGroupPoints K GLₙ)).IsMulRightInvariant] :
    IsTwistedCosetCondition θᵥ rᵥ (U : Set _) := by
  let E : OpenSubgroup (PlaceGroupPoints K Wₙ v₀) := ⟨U, isOpen_localIntegralSubgroup K L n v⟩
  let F : OpenSubgroup (PlaceGroupPoints K GLₙ v₀) := ⟨V, isOpen_glIntegralSubgroup K n v⟩
  have hlc := (isClosed_twistedCentralizer θᵥ (continuous_weilPlaceTwist K L σ n v₀) rᵥ).locallyCompactSpace
  let mC : Measure (twistedCentralizer θᵥ rᵥ) := Measure.haar
  let : mC.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (twistedCentralizer θᵥ rᵥ)).IsHaarMeasure
  let : mC.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mC
    (h.twistedCentralizer_mul_comm v₀)
  let : (NE.localMeasure v₀).IsMulRightInvariant := NE.local_rightInvariant v₀
  let : (NF.localMeasure v₀).IsMulRightInvariant := NF.local_rightInvariant v₀
  refine isTwistedCosetCondition_of_unit_matching θᵥ (continuous_weilPlaceTwist K L σ n v₀) rᵥ
    E (isCompact_localIntegralSubgroup K L n v) (twist_mem_localIntegralFamily K L σ n v₀) hr
    qᵥ F (isCompact_glIntegralSubgroup K n v) hq hcoset (h.centralizerEquiv v₀)
    (localCentralizerEquiv_mem_unit h v hx) (NE.localMeasure v₀) (NF.localMeasure v₀)
    ((NE.unit_volume v₀ hv).trans (NF.unit_volume v₀ hv).symm) mC ?_
  intro ν₁ ν₂ h₁ h₂
  have hm := h.orbitalIntegral_eq v₀ NE NF _ _ hunit mC ν₁ ν₂ h₁ h₂
  rwa [weilUnitTest_comp, glUnitTest_comp] at hm

include h in
set_option maxHeartbeats 2000000 in
/-- A finite set containing all bad places for the integral coset conditions of the norm pair. -/
theorem exists_goodPlaces_coset
    (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (hS : ∀ w : InfinitePlace K, (Sum.inl w : Place K) ∈ S)
    {R₀ : GL (Fin n) L} {Q₀ : GL (Fin n) K}
    (hr : weilAdelicMap K L n r = AdelicGL.rational L n R₀)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n q = AdelicGL.rational K n Q₀)
    (hsep : IsRegularSemisimple Q₀)
    (hunit : ∀ (v : FinitePlace K), v₀ ∉ S →
      AreConcordant (localGalois K L σ v₀) l (NF.coordinateMeasure Q)
        (NE.coordinateMeasure P) (weilUnitTest K L n v) (glUnitTest K n v))
    [(Measure.haar : Measure (AdelicGroupPoints K Wₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (AdelicGroupPoints K GLₙ)).IsMulRightInvariant] :
    ∃ T : Finset (Place K), S ⊆ T ∧ (∀ i ∉ T,
      (atPlace K Wₙ i r ∈ localIntegralFamily K L n i ∧
        IsTwistedCosetCondition (weilPlaceTwist K L σ n i) (atPlace K Wₙ i r)
          (localIntegralFamily K L n i : Set _)) ∧
      (atPlace K GLₙ i q ∈ glIntegralFamily K n i ∧
        IsTwistedCosetCondition (MonoidHom.id _) (atPlace K GLₙ i q)
          (glIntegralFamily K n i : Set _))) ∧
      (∀ v : FinitePlace K, v₀ ∉ T → xᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v)) := by
  classical
  have hevent : ∀ᶠ v : FinitePlace K in Filter.cofinite,
      rᵥ ∈ U ∧ xᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v) ∧
        integralSeparable (placeIntegers K v) (Q qᵥ) := by
    filter_upwards [eventually_map_mem_localIntegers K L n R₀,
      eventually_map_mem_localIntegers K L n y, eventually_integral_separable K n Q₀ hsep] with v hr' hx' hq'
    refine ⟨?_, hx', ?_⟩
    · change P rᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v)
      have he : P rᵥ = Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L v₀).toRingHom R₀ :=
        localize_weil_rational K L n hloc hr v₀
      rw [he]
      exact hr'
    · have he : Q qᵥ = Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v₀)) Q₀ :=
        localize_gl_rational K n hq v₀
      rw [he]
      exact hq'
  let j : FinitePlace K ↪ Place K := ⟨Sum.inr, Sum.inr_injective⟩
  let bad := (Filter.eventually_cofinite.mp hevent).toFinset.map j
  have hgood (v : FinitePlace K) (hv : v₀ ∉ S ∪ bad) :
      rᵥ ∈ U ∧ xᵥ ∈ integralSubgroup (Fin n) (localIntegers K L v) ∧
        integralSeparable (placeIntegers K v) (Q qᵥ) := by
    by_contra hb
    exact hv (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨v, by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hb, rfl⟩))
  refine ⟨S ∪ bad, Finset.subset_union_left, ?_, fun v hv => (hgood v hv).2.1⟩
  intro i hi
  cases i with
  | inl w => exact (hi (Finset.mem_union_left _ (hS w))).elim
  | inr v =>
    have hvs : v₀ ∉ S := fun hv => hi (Finset.mem_union_left _ hv)
    obtain ⟨hrv, hxv, hqv⟩ := hgood v hi
    obtain ⟨hqv, hcos⟩ := glPlace_integral_coset v hqv
    exact ⟨⟨hrv, weilPlace_coset h NE NF v hvs hrv hqv hxv hcos (hunit v hvs)⟩, hqv, hcos⟩

end Langlands.TraceFormula
