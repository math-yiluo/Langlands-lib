import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFromExpansion

/-! # Cyclic induction comparison from geometric trace expansions -/

noncomputable section

universe uK uL

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.JacquetLanglands Langlands.Analysis.OperatorIdeals Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)
set_option hygiene false in local notation "H₁" => normOneSubgroup L Hₘ
set_option hygiene false in local notation "G₁" => normOneSubgroup K Gₘₗ
set_option hygiene false in local notation "ΓH" => rationalNormOneSubgroup L Hₘ
set_option hygiene false in local notation "ΓG" => rationalNormOneSubgroup K Gₘₗ

/-- The comparison of ordinary and weighted traces from their geometric expansions,
compatible matching terms, and the two orbital vanishing conditions. -/
def GeneralLinearInductionTraceFromExpansionsStatement : Prop :=
  ∀ (K : Type uK) [Field K] [NumberField K] (L : Type uL) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (b : Module.Basis (Fin l) K L) (m : ℕ)
    (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
    (hiH : Function.Injective (characterRestrict iH))
    [(characterRestrict iH).range.FiniteIndex]
    (IH : Type uL) [Fintype IH]
    (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
    [(Measure.haar : Measure H₁).IsMulRightInvariant]
    (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
    (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (IG : Type uK) [Fintype IG]
    (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
    [(Measure.haar : Measure G₁).IsMulRightInvariant],
    let μH : Measure (AdelicGroupPoints L Hₘ) := Measure.haar
    let μG : Measure (AdelicGroupPoints K Gₘₗ) := Measure.haar
    ∀ (ω : AdelicGroupPoints K Gₘₗ →* Circle), Continuous ω →
    (∀ g ∈ positiveRationalSubgroup K Gₘₗ TG iG, ω g = 1) →
    ∀ (ωQ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ),
    (∀ g : AdelicGroupPoints K Gₘₗ,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup K Gₘₗ TG iG) g) = (ω g : ℂ)) →
    ∀ (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG) →L[ℂ]
        Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG)),
    (∀ ψ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG),
      (M ψ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)
        =ᵐ[positiveRationalQuotientHaarMeasure K Gₘₗ TG iG] fun x => ωQ x * ψ x) →
    ∀ (f : C_c(AdelicGroupPoints L Hₘ, ℂ)) (w : Langlands.Global.FinitePlace L)
      (hf : Integrable f μH), GeneralLinearSimpleTraceExpansion L m TH iH hiH IH eH hcH w f hf →
    ∀ (φ : C_c(AdelicGroupPoints K Gₘₗ, ℂ)) (v : Langlands.Global.FinitePlace K)
      (hφ : Integrable φ μG),
      GeneralLinearSimpleTraceExpansion K (m * l) TG iG hiG IG eG hcG v φ hφ →
    let fOne : H₁ → ℂ := fun x =>
      ∫ a, f (positivePointMap L Hₘ TH iH a * x)
        ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
    let φOne : G₁ → ℂ := fun x =>
      ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x)
        ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
    let ωOne : G₁ →* Circle := ω.comp (normOneSubgroup K Gₘₗ).subtype
    ∀ c : ℂ,
      (∀ r ∈ ΓH, ∀ q ∈ ΓG,
        ∀ (r' : GeneralLinear m L) (q' y : GeneralLinear (m * l) K),
        GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
          AdelicGL.rational L m r' →
        GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
          AdelicGL.rational K (m * l) q' →
        restrictionEmbedding b m r' * y = y * q' →
        (IsRegularElliptic (FiniteAdelicGL.localProjection L m w
            (AdelicGL.finite L m (AdelicGL.rational L m r'))) ∨
          IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
            (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q')))) →
        ∀ (dr : TwistedGeometricMeasures ΓH (MonoidHom.id H₁) r Measure.haar)
          (dq : TwistedGeometricMeasures ΓG (MonoidHom.id G₁) q Measure.haar),
          dr.term fOne = c * dq.weightedTerm ωOne φOne) →
      (∀ q ∈ ΓG, ∀ q' : GeneralLinear (m * l) K,
        GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
          AdelicGL.rational K (m * l) q' →
        IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
          (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q'))) →
        (∀ (r' : GeneralLinear m L) (y : GeneralLinear (m * l) K),
          restrictionEmbedding b m r' * y ≠ y * q') →
        ∀ dq : TwistedGeometricMeasures ΓG (MonoidHom.id G₁) q Measure.haar,
          dq.weightedTerm ωOne φOne = 0) →
      (∀ r ∈ ΓH, ∀ r' : GeneralLinear m L,
        GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
          AdelicGL.rational L m r' →
        ¬ IsRegularSemisimple (restrictionEmbedding b m r') → ∀ x : H₁, fOne (x⁻¹ * r * x) = 0) →
      IsTraceClass (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH μH f hf) ∧
      IsTraceClass ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG μG φ hφ).comp M) ∧
      operatorTrace (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH μH f hf) =
        (l : ℂ) * c *
          operatorTrace ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG μG φ hφ).comp M)

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup twistedCentralizer
  Global.AdelicGroupPoints.topologicalSpace haarQuotientL2IntegratedAction

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
theorem generalLinearInductionTraceFromExpansions :
    GeneralLinearInductionTraceFromExpansionsStatement.{uK, uL} := by
  intro K _ _ L _ _ _ _ σ l hσ b m TH iH hiH _ IH _ eH hcH _ TG iG hiG _ IG _ eG hcG _
    μH μG ω hωc hω1 ωQ hωQ M hM f w hf hUpper φ v hφ hLower fOne φOne ωOne c hMatch hOff hZero
  obtain ⟨hClassH, mH, r, hrD, hrReg, hrC, hrSum⟩ := hUpper
  obtain ⟨hClassG, mG, q, hqD, hqReg, hqC, hqSum⟩ :=
    generalLinearSimpleWeightedTraceFromExpansion K (m * l) TG iG hiG IG eG hcG ω hωc hω1
      ωQ hωQ M hM v φ hφ hLower
  refine ⟨hClassH, hClassG, ?_⟩
  -- matrix coordinates of the representatives
  have hrCoord (j : Fin mH) : ∃ a : GeneralLinear m L,
      GeneralLinearGroupPoints.adelicHomeomorph L m
        (((r j : rationalNormOneSubgroup L Hₘ) : normOneSubgroup L Hₘ) :
          AdelicGroupPoints L Hₘ) = AdelicGL.rational L m a := by
    obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_gl_iff _).mp (r j).2
    exact ⟨a, ha.symm⟩
  choose rc hrc using hrCoord
  have hqCoord (k : Fin mG) : ∃ a : GeneralLinear (m * l) K,
      GeneralLinearGroupPoints.adelicHomeomorph K (m * l)
        (((q k : rationalNormOneSubgroup K Gₘₗ) : normOneSubgroup K Gₘₗ) :
          AdelicGroupPoints K Gₘₗ) = AdelicGL.rational K (m * l) a := by
    obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_gl_iff _).mp (q k).2
    exact ⟨a, ha.symm⟩
  choose qc hqc using hqCoord
  have hrEll (j : Fin mH) : IsRegularElliptic (FiniteAdelicGL.localProjection L m w
      (AdelicGL.finite L m (AdelicGL.rational L m (rc j)))) := by
    rw [← hrc j]
    exact hrReg j
  have hqEll (k : Fin mG) : IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
      (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) (qc k)))) := by
    rw [← hqc k]
    exact hqReg k
  -- measures at the representatives
  have hdH (j : Fin mH) : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup L Hₘ)
      (MonoidHom.id (normOneSubgroup L Hₘ))
      ((r j : rationalNormOneSubgroup L Hₘ) : normOneSubgroup L Hₘ) Measure.haar) :=
    nonempty_geometricMeasures_of_isRegularSemisimple _ (hrc j)
      (isRegularSemisimple_of_localProjection_rational L m w (rc j) (hrEll j))
  have hdG (k : Fin mG) : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ)
      (MonoidHom.id (normOneSubgroup K Gₘₗ))
      ((q k : rationalNormOneSubgroup K Gₘₗ) : normOneSubgroup K Gₘₗ) Measure.haar) :=
    nonempty_geometricMeasures_of_isRegularSemisimple _ (hqc k)
      (isRegularSemisimple_of_localProjection_rational K (m * l) v (qc k) (hqEll k))
  let dH := fun j => (hdH j).some
  let dG := fun k => (hdG k).some
  have hBlockH : SimpleTraceGeometricExpansion (rationalNormOneSubgroup L Hₘ)
      (MonoidHom.id (normOneSubgroup L Hₘ)) Measure.haar fOne
      (operatorTrace (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH μH f hf)) r :=
    hrSum
  rw [(bundledGeometricTraceSum _ _ _ _ _ r hBlockH dH).2,
    bundledWeightedTraceSum _ _ _ _ _ q hqSum dG]
  refine sum_eq_mul_sum_of_pairing (fun j => (dH j).term fOne)
    (fun k => (dG k).weightedTerm ωOne φOne) c l
    (fun j k => ∃ y : GeneralLinear (m * l) K, restrictionEmbedding b m (rc j) * y = y * qc k)
    ?_ ?_ ?_ ?_
  · -- a nonzero term of `H` is related to a representative of `G`
    intro j hj
    by_cases hreg : IsRegularSemisimple (restrictionEmbedding b m (rc j))
    · obtain ⟨ρ, hρ⟩ := exists_rationalNormOne_gl (K := K) (n := m * l)
        (restrictionEmbedding b m (rc j))
      obtain ⟨e⟩ := nonempty_geometricMeasures_of_isRegularSemisimple _ hρ hreg
      have h1 := hMatch _ (r j).2 _ ρ.2 (rc j) _ 1 (hrc j) hρ (by rw [mul_one, one_mul])
        (Or.inl (hrEll j)) (dH j) e
      have h2 : e.weightedTerm ωOne φOne ≠ 0 := fun h0 => hj (by
        rw [h1, h0, mul_zero])
      obtain ⟨x, hx⟩ := e.exists_ne_zero_of_weightedTerm_ne_zero ωOne φOne h2
      obtain ⟨k, hk⟩ := hqC _ ρ.2 ⟨x, hx⟩
      obtain ⟨z, hz⟩ := exists_conj_coordinates_of_isTwistedConjugate (hqc k) hρ hk
      refine ⟨k, z⁻¹, ?_⟩
      rw [← hz]
      group
    · exact absurd ((dH j).term_eq_zero fOne (hZero _ (r j).2 (rc j) (hrc j) hreg)) hj
  · -- a representative of `H` is related to at most one representative of `G`
    rintro j k k' ⟨y, hy⟩ ⟨y', hy'⟩
    apply hqD
    refine isTwistedConjugate_of_conj_coordinates _ _ (hqc k) (hqc k') (z := y⁻¹ * y') ?_
    have e1 : qc k = y⁻¹ * restrictionEmbedding b m (rc j) * y := by
      rw [mul_assoc, hy, inv_mul_cancel_left]
    have e2 : qc k' = y'⁻¹ * restrictionEmbedding b m (rc j) * y' := by
      rw [mul_assoc, hy', inv_mul_cancel_left]
    rw [e1, e2]
    group
  · -- related terms match
    rintro j k ⟨y, hy⟩
    exact hMatch _ (r j).2 _ (q k).2 (rc j) (qc k) y (hrc j) (hqc k) hy
      (Or.inl (hrEll j)) (dH j) (dG k)
  · -- a representative of `G` with nonzero term is related to exactly `l` representatives
    intro k hk
    have hQ : IsRegularElliptic (qc k) :=
      isRegularElliptic_of_localProjection_rational v _ (hqEll k)
    have hex : ∃ (s : GeneralLinear m L) (y : GeneralLinear (m * l) K),
        restrictionEmbedding b m s * y = y * qc k := by
      by_contra hne
      push Not at hne
      exact right_ne_zero_of_mul hk (hOff _ (q k).2 (qc k) (hqc k) (hqEll k) hne (dG k))
    obtain ⟨s₀, y₀, h₀⟩ := hex
    refine card_filter_restrictionEmbedding_conj hσ b rc ?_ hQ ?_ h₀
    · intro j j' z hz
      exact hrD j j' (isTwistedConjugate_of_conj_coordinates _ _ (hrc j) (hrc j') hz)
    · intro s y hy
      have hsreg : IsRegularSemisimple (restrictionEmbedding b m s) := by
        have hs : restrictionEmbedding b m s = (y⁻¹)⁻¹ * qc k * y⁻¹ := by
          rw [inv_inv, ← hy, mul_inv_cancel_right]
        change (restrictionEmbedding b m s :
          Matrix (Fin (m * l)) (Fin (m * l)) K).charpoly.Separable
        rw [hs, charpoly_glConj]
        exact hQ.1
      obtain ⟨ρ, hρ⟩ := exists_rationalNormOne_gl (K := L) (n := m) s
      obtain ⟨e⟩ := nonempty_geometricMeasures_of_isRegularSemisimple _ hρ
        (isRegularSemisimple_of_restrictionEmbedding hσ b hsreg)
      have h1 := hMatch _ ρ.2 _ (q k).2 s (qc k) y hρ (hqc k) hy (Or.inr (hqEll k)) e (dG k)
      have h2 : e.term fOne ≠ 0 := by
        rw [h1]
        exact hk
      obtain ⟨x, hx⟩ := e.exists_ne_zero_of_term_ne_zero fOne h2
      obtain ⟨j, hj⟩ := hrC _ ρ.2 ⟨x, hx⟩
      obtain ⟨z, hz⟩ := exists_conj_coordinates_of_isTwistedConjugate (hrc j) hρ hj
      exact ⟨j, z, hz⟩

end Langlands.TraceFormula
