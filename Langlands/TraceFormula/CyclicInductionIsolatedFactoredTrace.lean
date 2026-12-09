import Langlands.TraceFormula.CyclicInductionAdelicOrbitAgreement
import Langlands.TraceFormula.CyclicInductionIsolatedTraceNonvanishing
import Langlands.TraceFormula.CyclicInductionUniformTraceFromExpansions

/-! # The trace of the selecting tensor on the isolated restriction class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions

universe u

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance glMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _

private local instance glBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in local notation "GLₘ" =>
  GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in local notation "Wₘ" =>
  weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in local notation "GLₙ" =>
  GroupScheme.GeneralLinear.groupScheme (Fin (m * d)) (CommRingCat.of K)
set_option hygiene false in local notation "AH" => AdelicGroupPoints L GLₘ
set_option hygiene false in local notation "AG" => AdelicGroupPoints K GLₙ
set_option hygiene false in local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in local notation "G" => normOneSubgroup K GLₙ
set_option hygiene false in local notation "RH" => rationalNormOneSubgroup L GLₘ
set_option hygiene false in local notation "RG" => rationalNormOneSubgroup K GLₙ
set_option hygiene false in local notation "P" => weilAdelicComparison K L m
set_option hygiene false in local notation "EH" => GeneralLinearGroupPoints.adelicHomeomorph L m
set_option hygiene false in local notation "EG" => GeneralLinearGroupPoints.adelicHomeomorph K (m * d)

variable (b : Module.Basis (Fin d) K L)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ GLₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)

set_option hygiene false in
local notation "αH" => normalizedPositiveHaarMeasure L GLₘ TH iH hiH IH eH hcH
set_option hygiene false in
local notation "αG" => normalizedPositiveHaarMeasure K GLₙ TG iG hiG IG eG hcG
set_option hygiene false in local notation "emb[" v "]" =>
  algebraRestrictionEmbedding (localBasis K L b v) m
set_option hygiene false in local notation "wt[" v "]" =>
  ω.comp ((ofPlace K GLₙ v).comp (localGLEquiv K (m * d) v).symm.toMonoidHom)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4000 in
/-- The selected upper tensor has nonzero trace if its surviving rational
orbits have one lower restriction polynomial, its selected geometric term
is nonzero, and regularizing the distinguished factor gives a matching
comparison pair and preserves all values above that lower class. -/
def CyclicInductionIsolatedFactoredTraceStatement : Prop :=
  ∀ (_TG : CommGroupScheme (Spec (CommRingCat.of K))) (_iG : _TG.toGrp ⟶ GLₙ)
    (_hiG : Function.Injective (characterRestrict _iG)) [(characterRestrict _iG).range.FiniteIndex]
    (_IG : Type u) [Fintype _IG] (_eG : _TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) _IG)
    (_hcG : IsCentral _iG),
  ∀ [(Measure.haar : Measure H).IsMulRightInvariant] [(Measure.haar : Measure G).IsMulRightInvariant]
    (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
  ∀ (χ : HeckeCharacter K), χ.HasNormKernel L →
  ∀ (ω : AG →* Circle), (∀ x, (ω x : ℂ) = (χ.adelicDeterminant (m * d) (EG x) : ℂ)) →
  ∀ (S : Finset (Place K)), (∀ v : InfinitePlace K, (Sum.inl v : Place K) ∈ S) →
  ∀ (μG : ∀ v, Measure (GeneralLinear (m * d) (placeCompletion K v)))
    (μH : ∀ v, Measure (GeneralLinear m (LocalBaseChangeAlgebra K L v))),
    (∀ v ∈ S, (μG v).IsHaarMeasure ∧ (μH v).IsHaarMeasure) →
  ∀ (Δ : ∀ v, GeneralLinear m (LocalBaseChangeAlgebra K L v) → ℂ),
    (∀ x : GeneralLinear m L, IsRegularSemisimple (restrictionEmbedding b m x) →
      (Function.mulSupport fun v => Δ v (localRational K L m v x)).Finite ∧
      ∏ᶠ v, Δ v (localRational K L m v x) = 1) →
    (∀ (v : InfinitePlace K) (z : (placeCompletion K (.inl v))ˣ)
      (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl v))),
        Δ (.inl v) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl v))
          (LocalBaseChangeAlgebra K L (.inl v))).toMonoidHom (z * z)) * x) = Δ (.inl v) x) →
    (∀ p : FinitePlace K, (Sum.inr p : Place K) ∉ S →
      ∀ (μ₁ : Measure (GeneralLinear (m * d) (placeCompletion K (.inr p))))
        (μ₂ : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr p)))),
      μ₁.IsHaarMeasure → μ₂.IsHaarMeasure →
      μ₁ (glUnitSet K (m * d) (.inr p)) = 1 → μ₂ (localUnitSet K L m (.inr p)) = 1 →
      AreWeightedTransferMatching emb[.inr p] wt[.inr p] (Δ (.inr p)) μ₁ μ₂
        ((glUnitSet K (m * d) (.inr p)).indicator 1) ((localUnitSet K L m (.inr p)).indicator 1)) →
  ∀ (p : FinitePlace K) (w : FinitePlace L) (v : FinitePlace K)
    (q₀ : GeneralLinear (m * d) K),
    IsRegularElliptic (FiniteAdelicGL.localProjection K (m * d) v
      (AdelicGL.finite K (m * d) (AdelicGL.rational K (m * d) q₀))) →
  ∀ (φloc : ∀ v, GeneralLinear (m * d) (placeCompletion K v) → ℂ)
    (locF locG : ∀ v, GeneralLinear m (LocalBaseChangeAlgebra K L v) → ℂ),
    (∀ v ∈ S, Continuous (φloc v) ∧ HasCompactSupport (φloc v)) →
    (∀ v ∈ S, Continuous (locG v) ∧ HasCompactSupport (locG v)) →
    (∀ v ∈ S, AreWeightedTransferMatching emb[v] wt[v] (Δ v) (μG v) (μH v) (φloc v) (locG v)) →
    (∃ p' : FinitePlace K, (Sum.inr p' : Place K) ∈ S ∧
      (∀ y, φloc (.inr p') y ≠ 0 → IsRegularSemisimple y) ∧
      ∀ x, locG (.inr p') x ≠ 0 → IsRegularSemisimple (emb[.inr p'] x)) →
    (∀ v ∈ S, v ≠ Sum.inr p → locF v = locG v) →
    (∀ x y, emb[.inr p] x = y⁻¹ * Matrix.GeneralLinearGroup.map
      (algebraMap K (placeCompletion K (.inr p))) q₀ * y → locF (.inr p) x = locG (.inr p) x) →
  ∀ (φ : AG → ℂ) (f g : AH → ℂ),
    IsAdelicFactorization K S (fun v z => φloc v (localGLEquiv K (m * d) v z))
      (glIntegralFamily K (m * d)) φ →
    IsAdelicFactorization K S (fun v z => locF v (localPointsEquiv K L m v z))
      (localIntegralFamily K L m) (f ∘ P) →
    IsAdelicFactorization K S (fun v z => locG v (localPointsEquiv K L m v z))
      (localIntegralFamily K L m) (g ∘ P) →
  ∀ (hf : Integrable f (Measure.haar : Measure AH)),
    GeneralLinearSimpleTraceExpansion L m TH iH hiH IH eH hcH w f hf →
    let fOne : H → ℂ := fun x => ∫ a, f (positivePointMap L GLₘ TH iH a * x.val) ∂αH
    (∀ (r : RH) (x : GeneralLinear m L), EH r.val.val = AdelicGL.rational L m x →
      (∃ y : H, fOne (y⁻¹ * r.val * y) ≠ 0) →
      (restrictionEmbedding b m x).val.charpoly = q₀.val.charpoly) →
    (∃ (r : RH) (D : TwistedGeometricMeasures RH (MonoidHom.id H) r.val Measure.haar),
      D.term fOne ≠ 0) →
    operatorTrace (haarQuotientL2IntegratedAction L GLₘ TH iH hiH IH eH hcH Measure.haar f hf) ≠ 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compare every contributing geometric term with the same weighted
term on the lower group, using the matching comparison tensor. -/
theorem cyclicInductionIsolatedFactoredTrace :
    CyclicInductionIsolatedFactoredTraceStatement b TH iH hiH IH eH hcH := by
  intro TG iG hiG _ IG _ eG hcG _ _ σ hσ χ hχ ω hω S hS μG μH hμ Δ hProd hPos hUnit
    p w v q₀ hEll φloc locF locG hφloc hlocG hLoc _ hEqual hKeep φ f g hφ hf facG hint hExp fOne hIso hNV
  classical
  have hqReg := isRegularSemisimple_of_localProjection_rational K (m * d) v q₀ hEll
  obtain ⟨q, hq⟩ := exists_rationalNormOne_gl (K := K) (n := m * d) q₀
  obtain ⟨Dq⟩ := nonempty_geometricMeasures_of_isRegularSemisimple (K := K) (n := m * d)
    q.val (a := q₀) hq hqReg
  have hωc : Continuous ω := by
    apply continuous_induced_rng.2
    change Continuous (fun x => (ω x : ℂ))
    simp only [hω]
    exact Units.continuous_val.comp ((χ.adelicDeterminant (m * d)).continuous.comp (EG).continuous)
  obtain ⟨c, _, hRelated⟩ := cyclicInductionRegularTermAtLevel K L d b m
    TH iH hiH IH eH hcH TG iG hiG IG eG hcG ω μG μH Δ σ χ S hσ hχ hω hωc hS hμ hProd hPos hUnit
  have hmatch := hRelated g φ locG φloc hlocG hφloc facG hφ hLoc
  have hm : 0 < m := pos_of_mul_pos_left (rank_pos_of_isRegularElliptic hEll) (Nat.zero_le d)
  let φOne : G → ℂ := fun x => ∫ a, φ (positivePointMap K GLₙ TG iG a * x.val) ∂αG
  let ωOne := ω.comp (normOneSubgroup K GLₙ).subtype
  let z := (c : ℂ) * Dq.weightedTerm ωOne φOne
  obtain ⟨r₀, d₀, h₀⟩ := hNV
  refine cyclicInductionIsolatedTraceNonvanishing b TH iH hiH IH eH hcH w f g hint hExp
    q₀ hqReg z hIso ?_ ?_ r₀ d₀ h₀
  · intro r r' hr hp x
    exact cyclicInductionAdelicOrbitAgreement TH iH b p S ⟨IH, inferInstance, ⟨eH⟩⟩
      (localIntegralFamily K L m) f g _ _ hf facG
      (fun a ha hne => congrArg (fun F => F ∘ localPointsEquiv K L m a) (hEqual a ha hne))
      q₀ hqReg (fun x y hy => hKeep (localPointsEquiv K L m (.inr p) x) y hy)
      r.val r' hr hp x αH
  · intro r r' y hr hy dr
    have hreg : IsRegularSemisimple (restrictionEmbedding b m r') := by
      apply (isRegularSemisimple_conj_iff y _).mp
      rwa [mul_assoc, hy, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hmatch r.val q.val r' q₀ y hr hq hy hm hreg dr Dq

end Langlands.TraceFormula
