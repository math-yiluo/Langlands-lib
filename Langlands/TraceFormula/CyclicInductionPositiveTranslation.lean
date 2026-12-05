import Langlands.TraceFormula.CyclicInductionFullMatching
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.TraceFormula.AdelicFactorizationTopology

/-!
# Positive translation of matching induction tests

At an archimedean place the two positive-center actions correspond to scalar matrices of the
same positive real number. This number is a square in the base completion, so the assumed
invariance of the archimedean transfer factor preserves matching under the translation.
The finite local tests and the integral conditions away from the finite set are preserved.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.JacquetLanglands Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace isMulRightInvariant_map

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

private theorem scalar_mem_center {F : Type*} [CommRing F] {m : ℕ} (a : Fˣ) :
    (GeneralLinear.scalar a : GeneralLinear m F) ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.mpr fun x => (Matrix.GeneralLinearGroup.scalar_commute _ x).symm

private theorem restriction_scalar {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {l m : ℕ} (b : Module.Basis (Fin l) F E) (z : Fˣ) :
    algebraRestrictionEmbedding b m
      (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom z)) =
      GeneralLinear.scalar z := by
  apply Units.ext
  exact (algebraRestrictionMatrixAlgHom b m).commutes (z : F)

private theorem weightedOrbitalIntegral_central_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (ω : G →* Circle) (q : G) {s : G} (hs : s ∈ Subgroup.center G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) q, ω c = 1)
    (hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (s * q), ω c = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) q))) (φ : G → ℂ) :
    weightedOrbitalIntegral ω (s * q) hω'
        (ν.map (leftQuotientEquivOfEq
          (twistedCentralizer_central_mul (MonoidHom.id G) hs q).symm)) φ =
      weightedOrbitalIntegral ω q hω ν (fun x => φ (s * x)) := by
  let e := leftQuotientEquivOfEq (twistedCentralizer_central_mul (MonoidHom.id G) hs q).symm
  unfold weightedOrbitalIntegral
  rw [show ν.map e = ν.map e.toMeasurableEquiv from rfl, integral_map_equiv]
  congr 1
  funext p
  induction p using Quotient.inductionOn with
  | h x =>
    change (ω x : ℂ) * φ (x⁻¹ * (s * q) * x) = (ω x : ℂ) * φ (s * (x⁻¹ * q * x))
    rw [← mul_assoc x⁻¹ s, Subgroup.mem_center_iff.mp hs x⁻¹]
    simp only [mul_assoc]

set_option maxHeartbeats 1500000 in
private theorem weightedMatching_scalar_translate
    {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E] [IsTopologicalRing E]
    {l m : ℕ} (b : Module.Basis (Fin l) F E)
    [MeasurableSpace (GeneralLinear (m * l) F)] [BorelSpace (GeneralLinear (m * l) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    {ω : GeneralLinear (m * l) F →* Circle} {Δ : GeneralLinear m E → ℂ}
    {μG : Measure (GeneralLinear (m * l) F)} {μH : Measure (GeneralLinear m E)}
    {φ : GeneralLinear (m * l) F → ℂ} {f : GeneralLinear m E → ℂ}
    (hcont : Continuous (algebraRestrictionEmbedding b m))
    (h : AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω Δ μG μH φ f)
    (z : Fˣ)
    (hΔ : ∀ x, Δ (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom z) * x) = Δ x) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω Δ μG μH
      (fun x => φ (GeneralLinear.scalar z * x))
      (fun x => f (GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom z) * x)) := by
  classical
  let embed := algebraRestrictionEmbedding b m
  let t : GeneralLinear m E := GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom z)
  let s : GeneralLinear (m * l) F := GeneralLinear.scalar z
  have ht := scalar_mem_center (m := m) (Units.map (algebraMap F E).toMonoidHom z)
  have hs := scalar_mem_center (m := m * l) z
  intro r hr
  let q := embed r
  have hq : embed (t * r) = s * q := by
    change (algebraRestrictionEmbedding b m) (t * r) = _
    rw [map_mul, restriction_scalar]
  have hreg : IsRegularSemisimple (embed (t * r)) := hq ▸ isRegularSemisimple_scalar_mul hr z
  have hm (q' : GeneralLinear (m * l) F) (hq' : embed (t * r) = q') :
      ∀ (μr : Measure (twistedCentralizer (MonoidHom.id _) (t * r)))
        [μr.IsHaarMeasure] [μr.IsMulRightInvariant]
        (μq : Measure (glCentralizer q')) [μq.IsHaarMeasure] [μq.IsMulRightInvariant]
        (νr : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (t * r))))
        (νq : Measure (LeftQuotient (glCentralizer q'))),
        IsCompatible (twistedCentralizer (MonoidHom.id _) (t * r)) μH μr νr →
        IsCompatible (glCentralizer q') μG μq νq →
        μr.map (fun x : twistedCentralizer (MonoidHom.id _) (t * r) => embed x) =
          μq.map Subtype.val →
        Δ r * (if hw : ∀ c ∈ glCentralizer q', ω c = 1 then
          weightedOrbitalIntegral ω q' hw νq φ else 0) = orbitalIntegral (t * r) νr f := by
    subst q'
    intro μr _ _ μq _ _ νr νq hνr hνq hμ
    rw [← hΔ r]
    exact h (t * r) hreg μr μq νr νq hνr hνq hμ
  intro μr _ _ μq _ _ νr νq hνr hνq hμ
  have er := (twistedCentralizer_central_mul (MonoidHom.id _) ht r).symm
  have eq : glCentralizer q = glCentralizer (s * q) :=
    (twistedCentralizer_central_mul (MonoidHom.id _) hs q).symm
  let Pr := subgroupContinuousMulEquivOfEq er
  let Pq := subgroupContinuousMulEquivOfEq eq
  let μr' := μr.map Pr
  let μq' := μq.map Pq
  have : μr'.IsHaarMeasure := Pr.isHaarMeasure_map μr
  have : μq'.IsHaarMeasure := Pq.isHaarMeasure_map μq
  have : μr'.IsMulRightInvariant := isMulRightInvariant_map Pr μr
  have : μq'.IsMulRightInvariant := isMulRightInvariant_map Pq μq
  have hmap : (μr'.map fun x : twistedCentralizer (MonoidHom.id _) (t * r) => embed x) =
      μq'.map (Subtype.val : glCentralizer (s * q) → _) := by
    have hrmeas : Measurable (fun x : twistedCentralizer (MonoidHom.id _) (t * r) => embed x) :=
      (hcont.comp continuous_subtype_val).measurable
    have hqmeas : Measurable (Subtype.val : glCentralizer (s * q) → _) :=
      continuous_subtype_val.measurable
    have hPr : Measurable (Pr : twistedCentralizer (MonoidHom.id _) r → _) :=
      Pr.continuous.measurable
    have hPq : Measurable (Pq : glCentralizer q → _) := Pq.continuous.measurable
    dsimp only [μr', μq']
    rw [Measure.map_map hrmeas hPr, Measure.map_map hqmeas hPq]
    exact hμ
  have hm' := hm (s * q) hq μr' μq' _ _ (isCompatible_of_eq er μH μr νr hνr)
    (isCompatible_of_eq eq μG μq νq hνq) hmap
  rw [show orbitalIntegral (t * r) (νr.map (leftQuotientEquivOfEq er)) f =
      orbitalIntegral r νr (fun x => f (t * x)) from
    twistedOrbitalIntegral_central_mul (MonoidHom.id _) ht r νr f] at hm'
  by_cases hw : ∀ c ∈ glCentralizer q, ω c = 1
  · have hw' : ∀ c ∈ glCentralizer (s * q), ω c = 1 := by rwa [← eq]
    rw [dite_eq_left hw', weightedOrbitalIntegral_central_mul ω q hs hw hw' νq φ] at hm'
    rwa [dite_eq_left hw]
  · have hw' : ¬ ∀ c ∈ glCentralizer (s * q), ω c = 1 := by rwa [← eq]
    rw [dite_eq_right hw'] at hm'
    rwa [dite_eq_right hw]

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) {m : ℕ}
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG)

set_option maxHeartbeats 2400000 in
/-- The local factors of the two adelic tests remain matching after corresponding positive
translations. -/
theorem induction_exists_positiveTranslate_localFactors (hm : 0 < m)
    {S : Finset (Place K)} (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (ω : AdelicGroupPoints K Gₘₗ →* Circle)
    (Δ : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (hΔ : ∀ (w : InfinitePlace K) (z : (placeCompletion K (.inl w))ˣ) x,
      Δ (.inl w) (GeneralLinear.scalar
        (Units.map (algebraMap (placeCompletion K (.inl w))
          (LocalBaseChangeAlgebra K L (.inl w))).toMonoidHom (z * z)) * x) = Δ (.inl w) x)
    (μG : ∀ i, Measure (GeneralLinear (m * l) (placeCompletion K i)))
    (μH : ∀ i, Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
    (f : AdelicGroupPoints L Hₘ → ℂ) (φ : AdelicGroupPoints K Gₘₗ → ℂ)
    (fS : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (φS : ∀ i, GeneralLinear (m * l) (placeCompletion K i) → ℂ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localPointsHomeomorph K L m i)
      (localIntegralFamily K L m) (f ∘ weilAdelicComparison K L m))
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localGLHomeomorph K (m * l) i)
      (glIntegralFamily K (m * l)) φ)
    (hmatch : ∀ i ∈ S, AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b i) m)
      (localCharacter ω i) (Δ i) (μG i) (μH i) (φS i) (fS i))
    (a : intrinsicSubgroup L TH) :
    let aG := positivePointInductionEquiv b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm a
    ∃ (fa : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
      (φa : ∀ i, GeneralLinear (m * l) (placeCompletion K i) → ℂ),
      IsAdelicFactorization K S (fun i => fa i ∘ localPointsHomeomorph K L m i)
        (localIntegralFamily K L m)
        (fun x => f (positivePointMap L Hₘ TH iH a * weilAdelicComparison K L m x)) ∧
      IsAdelicFactorization K S (fun i => φa i ∘ localGLHomeomorph K (m * l) i)
        (glIntegralFamily K (m * l)) (fun x => φ (positivePointMap K Gₘₗ TG iG aG * x)) ∧
      ∀ i ∈ S, AreWeightedTransferMatching
        (algebraRestrictionEmbedding (localBasis K L b i) m)
        (localCharacter ω i) (Δ i) (μG i) (μH i) (φa i) (fa i) := by
  intro aG
  let P := weilAdelicComparison K L m
  let pH := positivePointMap L Hₘ TH iH a
  let pW := P.symm pH
  let pG := positivePointMap K Gₘₗ TG iG aG
  let zW (i : Place K) := localPointsHomeomorph K L m i (atPlace K Wₘ i pW)
  let zG (i : Place K) := localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i pG)
  let embed (i : Place K) := algebraRestrictionEmbedding (localBasis K L b i) m
  have hι (i : Place K) : embed i (zW i) = zG i := by
    change embed i (localPointsEquiv K L m i (atPlace K Wₘ i pW)) =
      localGLEquiv K (m * l) i (atPlace K Gₘₗ i pG)
    rw [← localGLEquiv_atPlace_adelicInduction K L b m pW]
    change localGLEquiv K (m * l) i (atPlace K Gₘₗ i (adelicInduction K L b m (P pW))) = _
    rw [P.apply_symm_apply, adelicInduction_positivePointMap b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm]
  have hinj (i : Place K) : Function.Injective (embed i) := by
    intro x y h
    apply Units.ext
    exact algebraRestrictionMatrixAlgHom_injective m (localBasis K L b i) (congrArg Units.val h)
  have hGfinite (v : FinitePlace K) : atPlace K Gₘₗ (.inr v) pG = 1 :=
    atPlace_positivePointMap_finite K TG iG ⟨IG, inferInstance, ⟨eG⟩⟩ v aG
  have hzGfinite (v : FinitePlace K) : zG (.inr v) = 1 := by
    change localGLHomeomorph K (m * l) (.inr v) (atPlace K Gₘₗ (.inr v) pG) = 1
    rw [hGfinite, map_one]
  have hzWfinite (v : FinitePlace K) : zW (.inr v) = 1 := by
    apply hinj (.inr v)
    rw [hι, hzGfinite, map_one]
  refine ⟨fun i x => fS i (zW i * x), fun i x => φS i (zG i * x), ?_, ?_, ?_⟩
  · have hpW (x : AdelicGroupPoints K Wₘ) : P (pW * x) = pH * P x := by
      rw [map_mul, P.apply_symm_apply]
    change IsAdelicFactorization K S _ _ (fun x => f (pH * P x))
    simp only [← hpW]
    refine IsAdelicFactorization.mul_left K S _ (a := pW) hf ?_ ?_
    · intro i hi
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        apply (localPointsHomeomorph K L m (.inr v)).injective
        rw [map_one]
        exact hzWfinite v
    · intro i _ x
      exact congrArg (fS i) ((localPointsHomeomorph K L m i).map_mul _ _).symm
  · refine IsAdelicFactorization.mul_left K S _ (a := pG) hφ ?_ ?_
    · intro i hi
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v => exact hGfinite v
    · intro i _ x
      exact congrArg (φS i) ((localGLHomeomorph K (m * l) i).map_mul _ _).symm
  · intro i hi
    cases i with
    | inr v =>
      simp only [hzGfinite v, hzWfinite v, one_mul]
      exact hmatch _ hi
    | inl w =>
      let aPos := positiveScalarEquiv K (m * l) TG iG IG eG hiG (mul_pos_of_basis b hm) hcG aG
      let x : ℝ := ((aPos : ℝ≥0) : ℝ)
      have hx : 0 < x := by
        exact_mod_cast (Units.ne_zero aPos).bot_lt
      let z := Units.map (PositiveRealIdeles.realEmbedding K w).toMonoidHom
        (Units.mk0 (Real.sqrt x) (Real.sqrt_pos.2 hx).ne')
      have he : zG (.inl w) = GeneralLinear.scalar (z * z) := by
        change localGLEquiv K (m * l) (.inl w) (atPlace K Gₘₗ (.inl w) pG) = _
        rw [← map_adeleProjection_adelicHomeomorph,
          adelicHomeomorph_positivePointMap_eq K (m * l) TG iG IG eG hiG
            (mul_pos_of_basis b hm) hcG, Matrix.GeneralLinearGroup.map_scalar]
        apply congrArg GeneralLinear.scalar
        apply Units.ext
        change PositiveRealIdeles.realEmbedding K w x =
          PositiveRealIdeles.realEmbedding K w (Real.sqrt x) *
            PositiveRealIdeles.realEmbedding K w (Real.sqrt x)
        rw [← map_mul, ← pow_two, Real.sq_sqrt hx.le]
      have he' : zW (.inl w) = GeneralLinear.scalar
          (Units.map (algebraMap (placeCompletion K (.inl w))
            (LocalBaseChangeAlgebra K L (.inl w))).toMonoidHom (z * z)) := by
        apply hinj (.inl w)
        rw [hι, he]
        exact (restriction_scalar (localBasis K L b (.inl w)) (z * z)).symm
      simp only [he, he']
      exact weightedMatching_scalar_translate (localBasis K L b (.inl w))
        (continuous_localRestriction K L b m (.inl w)) (hmatch _ hi) (z * z) (hΔ w z)

end Langlands.TraceFormula
