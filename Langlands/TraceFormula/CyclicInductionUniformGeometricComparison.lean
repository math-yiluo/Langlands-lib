import Langlands.TraceFormula.CyclicInductionMatchingAtLevel
import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.CyclicInductionRationalData

/-!
# Uniform cyclic induction comparison of geometric expansions

Matching at a finite level concerns the whole tests. Given their ordinary and weighted
geometric expansions, the rational class pairing compares the two expansion values.
Enlarging a level by unit tests preserves matching and gives one positive scalar at all
levels containing the initial one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) m

set_option hygiene false in
local notation "ωloc[" i "]" => ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
  (MulEquiv.toMonoidHom (MulEquiv.symm (localGLEquiv K (m * l) i))))

set_option hygiene false in
local notation "rat[" i "]" => Units.map (show Matrix (Fin m) (Fin m) L →+*
    Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) from
  (Algebra.TensorProduct.includeRight :
    L →ₐ[K] placeCompletion K i ⊗[K] L).toRingHom.mapMatrix).toMonoidHom

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin l) K L) (m : ℕ)
  (ω : AdelicGroupPoints K Gₘₗ →* Circle)
  (μG : ∀ i : Place K, Measure (GeneralLinear (m * l) (placeCompletion K i)))
  (μH : ∀ i : Place K, Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
  (Δ : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)

local notation "AH" => AdelicGroupPoints L Hₘ
local notation "AG" => AdelicGroupPoints K Gₘₗ
local notation "H₁" => normOneSubgroup L Hₘ
local notation "G₁" => normOneSubgroup K Gₘₗ
local notation "RH" => rationalNormOneSubgroup L Hₘ
local notation "RG" => rationalNormOneSubgroup K Gₘₗ

variable (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH]
  (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
  [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG]
  (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
  [(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant]

local notation "ω₁" => MonoidHom.comp ω (Subgroup.subtype G₁)
local notation "averageH" => fun (f : AH → ℂ) (x : H₁) =>
  ∫ a, f (positivePointMap L Hₘ TH iH a * x) ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
local notation "averageG" => fun (φ : AG → ℂ) (x : G₁) =>
  ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x) ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG

/-- The two expansion values of an ordinary and a weighted geometric side for the
positive-factor averages of the adelic tests. -/
def CyclicInductionGeometricValues (f : AH → ℂ) (φ : AG → ℂ)
    (w : Langlands.Global.FinitePlace L) (v : Langlands.Global.FinitePlace K) (tH tG : ℂ) : Prop :=
  GeneralLinearGeometricExpansionAt L m w (averageH f) (fun r =>
    SimpleTraceGeometricExpansion RH (MonoidHom.id H₁) Measure.haar (averageH f) tH r) ∧
  GeneralLinearGeometricExpansionAt K (m * l) v (averageG φ) (fun q =>
    SimpleWeightedGeometricExpansion RG ω₁ Measure.haar (averageG φ) tG q)

variable (σ : L ≃ₐ[K] L) (κ : HeckeCharacter K)

/-- One positive scalar compares the ordinary and weighted geometric expansion values at all
levels containing `S₀`. The local measures and matching functions at the enlarged levels use
the same Haar normalization and the same unit matching outside `S₀`. -/
def CyclicInductionUniformGeometricComparisonStatement (S₀ : Finset (Place K)) : Prop :=
  have := ‹(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant›;
  have := ‹(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant›;
  0 < m → IsCyclicAlgebra σ l → κ.HasNormKernel L →
  (∀ g : AG, (ω g : ℂ) =
    (κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) : ℂ)) →
  (∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S₀) →
  (∀ i, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure) →
  (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S₀ →
    μG (.inr v) (glUnitSet K (m * l) (.inr v)) = 1 ∧
      μH (.inr v) (localUnitSet K L m (.inr v)) = 1) →
  (∀ r : GeneralLinear m L, IsRegularSemisimple (restrictionEmbedding b m r) →
    (Function.mulSupport fun i => Δ i (rat[i] r)).Finite ∧ ∏ᶠ i, Δ i (rat[i] r) = 1) →
  (∀ (a : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl a))ˣ)
      (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a))),
    Δ (.inl a) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl a))
      (LocalBaseChangeAlgebra K L (.inl a))).toMonoidHom (z * z)) * x) = Δ (.inl a) x) →
  (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S₀ →
    ∀ (μGv : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
      (μHv : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
      μGv.IsHaarMeasure → μHv.IsHaarMeasure →
      μGv (glUnitSet K (m * l) (.inr v)) = 1 →
      μHv (localUnitSet K L m (.inr v)) = 1 →
      AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) μGv μHv
        ((glUnitSet K (m * l) (.inr v)).indicator 1) ((localUnitSet K L m (.inr v)).indicator 1)) →
  ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset (Place K)), S₀ ⊆ S →
    ∀ (f : AH → ℂ) (φ : AG → ℂ),
      CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S f φ →
    ∀ w v tH tG, CyclicInductionGeometricValues K L l m ω TH iH hiH IH eH hcH
      TG iG hiG IG eG hcG f φ w v tH tG →
      tH = (l : ℂ) * (c : ℂ) * tG

private structure GeometricTracePair where
  upperTest : AH → ℂ
  lowerTest : AG → ℂ
  upperPlace : Langlands.Global.FinitePlace L
  lowerPlace : Langlands.Global.FinitePlace K
  upperValue : ℂ
  lowerValue : ℂ

set_option maxHeartbeats 2800000 in
/-- Compare geometric values of whole adelic tests at every enlarged level. -/
theorem cyclicInductionUniformGeometricComparison (S₀ : Finset (Place K)) :
    CyclicInductionUniformGeometricComparisonStatement K L l b m ω μG μH Δ
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG σ κ S₀ := by
  classical
  intro hm hσ hκ hω hinf hμ hvol hΔ hΔinf hunit
  let X := GeometricTracePair K L l m
  let Test (S : Finset (Place K)) (x : X) : Prop :=
    S₀ ⊆ S ∧
    CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S x.upperTest x.lowerTest ∧
    CyclicInductionGeometricValues K L l m ω TH iH hiH IH eH hcH TG iG hiG IG eG hcG
      x.upperTest x.lowerTest x.upperPlace x.lowerPlace x.upperValue x.lowerValue
  let upperValue (x : X) := x.upperValue
  let lowerValue (x : X) := (l : ℂ) * x.lowerValue
  have hOutside {S : Finset (Place K)} (hS : S₀ ⊆ S) {v : Langlands.Global.FinitePlace K}
      (hv : (Sum.inr v : Place K) ∉ S) : (Sum.inr v : Place K) ∉ S₀ := fun h => hv (hS h)
  have hmono (S S' : Finset (Place K)) (hSS' : S ⊆ S') (x : X)
      (hx : Test S x) : Test S' x := by
    obtain ⟨hS, hMatch, hValues⟩ := hx
    refine ⟨hS.trans hSS', CyclicInductionMatchingAtLevel.of_subset K L l b m ω μG μH Δ
      (fun a => hS (hinf a)) ?_ hSS' hMatch, hValues⟩
    intro v hv
    exact hunit v (hOutside hS hv) (μG (.inr v)) (μH (.inr v)) (hμ _).1 (hμ _).2
      (hvol v (hOutside hS hv)).1 (hvol v (hOutside hS hv)).2
  have hlev (S : Finset (Place K)) :
      ∃ c : ℝ, 0 < c ∧ ∀ x, Test S x → True ∧ upperValue x = c * lowerValue x := by
    by_cases hS : S₀ ⊆ S
    · obtain ⟨c, hc, hGM⟩ := generalLinearInductionGlobalMatching K L σ l hσ b m
        TH iH hiH IH eH hcH TG iG hiG IG eG hcG κ hκ ω hω S (fun a => hS (hinf a))
        μG μH (fun i _ => hμ i) Δ hΔ hΔinf (fun v hv => hunit v (hOutside hS hv))
      refine ⟨c, hc, ?_⟩
      rintro ⟨f, φ, w, v, tH, tG⟩ ⟨_, ⟨φloc, floc, hφc, hfc, hmatch, hv₀, hφfac, hffac⟩, hExp⟩
      obtain ⟨hA, hB⟩ := hGM φloc floc hφc hfc hmatch hv₀ φ f hφfac hffac w v
      obtain ⟨v₀, hv₀S, _, hfv₀⟩ := hv₀
      obtain ⟨hH, hG⟩ := hExp
      have heq := generalLinearInductionFromGeometricExpansions K L σ l hσ b m w v
        (averageH f) (averageG φ) ω₁ (c : ℂ) tH tG hH hG
        (fun r hr q hq r' q' y hr' hq' hy hEll =>
          term_eq_mul_weightedTerm RH RG Measure.haar Measure.haar r q
            (averageH f) (averageG φ) ω₁ (c : ℂ) (hA r hr q hq r' q' y hr' hq' hy hEll))
        (fun q hq q' hq' hEll hOff =>
          weightedTerm_eq_zero RG Measure.haar q (averageG φ) ω₁ (hB q hq q' hq' hEll hOff))
        (fun r _ r' hr' hnr x =>
          inductionAverage_zero_on_nonregular_orbit K L m hv₀S b TH iH hiH IH eH hcH TG iG hiG
            IG eG hcG hm _ f floc hffac hfv₀ r.val x.val r' hr' hnr)
      refine ⟨trivial, ?_⟩
      simpa only [upperValue, lowerValue, mul_assoc, mul_left_comm (l : ℂ) (c : ℂ)] using heq
    · exact ⟨1, one_pos, fun x hx => (hS hx.1).elim⟩
  obtain ⟨c, hc, hCompare⟩ := exists_uniform_pos_scalar_of_levels Test hmono
    (fun _ => True) upperValue lowerValue hlev
  refine ⟨c, hc, fun S hS f φ hMatch w v tH tG hExp => ?_⟩
  have heq := (hCompare S ⟨f, φ, w, v, tH, tG⟩ ⟨hS, hMatch, hExp⟩).2
  simpa only [upperValue, lowerValue, mul_assoc, mul_left_comm (l : ℂ) (c : ℂ)] using heq

end Langlands.TraceFormula
