import Langlands.TraceFormula.CyclicInductionMatchingAtLevel
import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.GeneralLinearInductionTraceFromExpansions

/-! # Uniform cyclic induction trace comparison from simple expansions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel
  generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

set_option hygiene false in
/-- The embedding `GL_m(E_i) → GL_{ml}(K_i)` defined by the basis `1 ⊗ b_j`. -/
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) m

set_option hygiene false in
/-- The local component of `ω` at the place `i`. -/
local notation "ωloc[" i "]" => ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
  (localGLEquiv K (m * l) i).symm.toMonoidHom)

set_option hygiene false in
/-- `Res_{L/K} GL_m (𝔸_K) → GL_m(𝔸_L)`. -/
local notation "ΦH" => fun g => AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₘ) Hₘ
  (GroupScheme.GeneralLinear.baseChangeIso (Fin m) (Spec.algebraMap K L)).hom
  (AdelicGaloisUnit.weilAdelicEquiv K L GLₘ g)

set_option hygiene false in
/-- The map `GL_m(L) → GL_m(E_i)`. -/
local notation "rat[" i "]" => Units.map (show Matrix (Fin m) (Fin m) L →+*
    Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) from
  (Algebra.TensorProduct.includeRight :
    L →ₐ[K] placeCompletion K i ⊗[K] L).toRingHom.mapMatrix).toMonoidHom

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin l) K L) (m : ℕ)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH))
  [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH]
  (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
  [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG))
  [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG]
  (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
  [(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant]
  (ω : AdelicGroupPoints K Gₘₗ →* Circle)
  (μG : (i : Place K) → Measure (GeneralLinear (m * l) (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)

/-- Ordinary expansions at two finite places and vanishing of the upper average on
orbits whose restriction is not regular semisimple. -/
def CyclicInductionSimpleExpansions
    (f : AdelicGroupPoints L Hₘ → ℂ) (φ : AdelicGroupPoints K Gₘₗ → ℂ) : Prop :=
  ∃ (w : Langlands.Global.FinitePlace L) (v : Langlands.Global.FinitePlace K)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints L Hₘ)))
    (hφ : Integrable φ (Measure.haar : Measure (AdelicGroupPoints K Gₘₗ))),
    GeneralLinearSimpleTraceExpansion L m TH iH hiH IH eH hcH w f hf ∧
    GeneralLinearSimpleTraceExpansion K (m * l) TG iG hiG IG eG hcG v φ hφ ∧
    let fOne : normOneSubgroup L Hₘ → ℂ := fun x =>
      ∫ a, f (positivePointMap L Hₘ TH iH a * x)
        ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
    ∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ r' : GL (Fin m) L,
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' →
      ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ x : normOneSubgroup L Hₘ, fOne (x⁻¹ * r * x) = 0

variable (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG) →L[ℂ]
    Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG))
  (σ : L ≃ₐ[K] L) (κ : HeckeCharacter K)
  (ωQ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)

/-- The cyclic induction trace comparison is uniform over enlargements of the starting
level for compact tests with simple expansions and local matching. -/
def CyclicInductionUniformTraceFromExpansionsStatement (S₀ : Finset (Place K)) : Prop :=
  IsCyclicAlgebra σ l →
    κ.HasNormKernel L →
    (∀ g : AdelicGroupPoints K Gₘₗ, (ω g : ℂ) =
      (κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) :
        ℂ)) →
    Continuous ω → (∀ g ∈ positiveRationalSubgroup K Gₘₗ TG iG, ω g = 1) →
    (∀ g : AdelicGroupPoints K Gₘₗ,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup K Gₘₗ TG iG) g) = (ω g : ℂ)) →
    (∀ ψ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG),
      (M ψ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)
        =ᵐ[positiveRationalQuotientHaarMeasure K Gₘₗ TG iG] fun x => ωQ x * ψ x) →
    (∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S₀) →
    (∀ i, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure) →
    (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S₀ →
      μG (.inr v) (glUnitSet K (m * l) (.inr v)) = 1 ∧
        μH (.inr v) (localUnitSet K L m (.inr v)) = 1) →
    (∀ r' : GL (Fin m) L, IsRegularSemisimple (restrictionEmbedding b m r') →
      (Function.mulSupport fun i => Δ i (rat[i] r')).Finite ∧ ∏ᶠ i, Δ i (rat[i] r') = 1) →
    (∀ (a : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl a))ˣ)
      (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a))),
      Δ (.inl a) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl a))
          (LocalBaseChangeAlgebra K L (.inl a))).toMonoidHom (z * z)) * x) = Δ (.inl a) x) →
    (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S₀ →
      ∀ (μGv : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
        (μHv : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
        μGv.IsHaarMeasure → μHv.IsHaarMeasure →
        μGv (glUnitSet K (m * l) (.inr v)) = 1 → μHv (localUnitSet K L m (.inr v)) = 1 →
        AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) μGv μHv
          ((glUnitSet K (m * l) (.inr v)).indicator 1)
          ((localUnitSet K L m (.inr v)).indicator 1)) →
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset (Place K), S₀ ⊆ S →
      ∀ (f : C_c(AdelicGroupPoints L Hₘ, ℂ)) (φ : C_c(AdelicGroupPoints K Gₘₗ, ℂ)),
        CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S f φ →
        CyclicInductionSimpleExpansions K L l b m TH iH hiH IH eH hcH TG iG hiG IG eG hcG f φ →
        CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c f φ

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem cyclicInductionUniformTraceFromExpansions (S₀ : Finset (Place K)) :
    CyclicInductionUniformTraceFromExpansionsStatement K L l b m TH iH hiH IH eH hcH
      TG iG hiG IG eG hcG ω μG μH Δ M σ κ ωQ S₀ := by
  intro hσ hκ hωκ hωc hω1 hωQ hM hinf hμ hvol hΔ hΔinf hunit
  classical
  let X := C_c(AdelicGroupPoints L Hₘ, ℂ) × C_c(AdelicGroupPoints K Gₘₗ, ℂ)
  let Test (S : Finset (Place K)) (x : X) : Prop := S₀ ⊆ S ∧
    CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S x.1 x.2 ∧
    CyclicInductionSimpleExpansions K L l b m TH iH hiH IH eH hcH TG iG hiG IG eG hcG x.1 x.2
  let RH (f : AdelicGroupPoints L Hₘ → ℂ) (hf : Integrable f Measure.haar) :=
    haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH Measure.haar f hf
  let RG (φ : AdelicGroupPoints K Gₘₗ → ℂ) (hφ : Integrable φ Measure.haar) :=
    (haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG Measure.haar φ hφ).comp M
  let Ok (x : X) : Prop := ∃ (hf : Integrable x.1 Measure.haar)
    (hφ : Integrable x.2 Measure.haar), IsTraceClass (RH x.1 hf) ∧ IsTraceClass (RG x.2 hφ)
  let tH (x : X) : ℂ := if hf : Integrable x.1 Measure.haar then operatorTrace (RH x.1 hf) else 0
  let tG (x : X) : ℂ :=
    (l : ℂ) * if hφ : Integrable x.2 Measure.haar then operatorTrace (RG x.2 hφ) else 0
  have hunitAt (S : Finset (Place K)) (hS : S₀ ⊆ S) (v : Langlands.Global.FinitePlace K)
      (hv : (Sum.inr v : Place K) ∉ S) : (Sum.inr v : Place K) ∉ S₀ := fun h => hv (hS h)
  have hmono : ∀ S S' : Finset (Place K), S ⊆ S' → ∀ x, Test S x → Test S' x := by
    rintro S S' hSS' x ⟨hS, hx, hExp⟩
    refine ⟨hS.trans hSS', ?_, hExp⟩
    exact CyclicInductionMatchingAtLevel.of_subset K L l b m ω μG μH Δ
      (fun a => hS (hinf a))
      (fun v hv => hunit v (hunitAt S hS v hv) (μG (.inr v)) (μH (.inr v)) (hμ _).1 (hμ _).2
        (hvol v (hunitAt S hS v hv)).1 (hvol v (hunitAt S hS v hv)).2) hSS' hx
  have hlev : ∀ S, ∃ c : ℝ, 0 < c ∧ ∀ x, Test S x → Ok x ∧ tH x = c * tG x := by
    intro S
    by_cases hS : S₀ ⊆ S
    · obtain ⟨c, hc, hmatch⟩ := generalLinearInductionGlobalMatching K L σ l hσ b m TH iH hiH IH eH
        hcH TG iG hiG IG eG hcG κ hκ ω hωκ S (fun a => hS (hinf a)) μG μH (fun i _ => hμ i)
        Δ hΔ hΔinf (fun v hv => hunit v (hunitAt S hS v hv))
      refine ⟨c, hc, ?_⟩
      rintro ⟨f, φ⟩ ⟨_, hLoc, hExp⟩
      obtain ⟨φloc, floc, hφc, hfc, hloc, hv₀, hφfac, hffac⟩ := hLoc
      obtain ⟨w, v, hf, hφ, hfExp, hφExp, hZero⟩ := hExp
      obtain ⟨hA, hB⟩ := hmatch φloc floc hφc hfc hloc hv₀ φ f hφfac hffac w v
      have hCompare := generalLinearInductionTraceFromExpansions K L σ l hσ b m TH iH hiH IH eH hcH
        TG iG hiG IG eG hcG ω hωc hω1 ωQ hωQ M hM f w hf hfExp φ v hφ hφExp (c : ℂ)
        (fun r hr q hq r' q' y hr' hq' hy hEll =>
          term_eq_mul_weightedTerm _ _ _ _ _ _ _ _ _ _ (hA r hr q hq r' q' y hr' hq' hy hEll))
        (fun q hq q' hq' hEll hNone => weightedTerm_eq_zero _ _ _ _ _ (hB q hq q' hq' hEll hNone)) hZero
      obtain ⟨hRH, hRG, hTrace⟩ := hCompare
      exact ⟨⟨hf, hφ, hRH, hRG⟩, by
        simp only [tH, tG, hf, hφ, ↓reduceDIte]
        exact hTrace.trans (by ring)⟩
    · exact ⟨1, one_pos, fun x hx => absurd hx.1 hS⟩
  obtain ⟨c, hc, h⟩ := exists_uniform_pos_scalar_of_levels Test hmono Ok tH tG hlev
  refine ⟨c, hc, fun S hS f φ hMark hExp => ?_⟩
  have hx : Test S (f, φ) := ⟨hS, hMark, hExp⟩
  obtain ⟨⟨hf, hφ, h1, h2⟩, h3⟩ := h S _ hx
  refine ⟨hf, hφ, h1, h2, ?_⟩
  simp only [tH, tG, hf, hφ, ↓reduceDIte] at h3
  rw [h3]
  ring

end Langlands.TraceFormula
