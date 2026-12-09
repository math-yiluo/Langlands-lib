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
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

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

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 270000 in
set_option maxRecDepth 4096 in
/-- Compare the two geometric terms of a regular restriction orbit using
factorization and local matching at the given level. The scalar depends on
the Haar factors and the level. -/
theorem cyclicInductionRegularTermAtLevel (S : Finset (Place K))
    (hσ : IsCyclicAlgebra σ l) (hκ : κ.HasNormKernel L)
    (hω : ∀ g, (ω g : ℂ) =
      (κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) : ℂ))
    (hωc : Continuous ω) (hS : ∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S)
    (hHaar : ∀ i ∈ S, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure)
    (hΔ : ∀ r' : GL (Fin m) L, IsRegularSemisimple (restrictionEmbedding b m r') →
      (Function.mulSupport fun i => Δ i (rat[i] r')).Finite ∧ ∏ᶠ i, Δ i (rat[i] r') = 1)
    (hΔinf : ∀ (a : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl a))ˣ)
      (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a))),
      Δ (.inl a) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl a))
          (LocalBaseChangeAlgebra K L (.inl a))).toMonoidHom (z * z)) * x) = Δ (.inl a) x)
    (hUnit : ∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
      ∀ (νG : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
        (νH : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
        νG.IsHaarMeasure → νH.IsHaarMeasure →
        νG (glUnitSet K (m * l) (.inr v)) = 1 → νH (localUnitSet K L m (.inr v)) = 1 →
        AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) νG νH
          ((glUnitSet K (m * l) (.inr v)).indicator 1)
          ((localUnitSet K L m (.inr v)).indicator 1)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (f : AdelicGroupPoints L Hₘ → ℂ) (φ : AdelicGroupPoints K Gₘₗ → ℂ)
        (floc : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
        (φloc : ∀ i, GeneralLinear (m * l) (placeCompletion K i) → ℂ),
        (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) →
        (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) →
        IsAdelicFactorization K S (fun i => floc i ∘ localPointsHomeomorph K L m i)
          (localIntegralFamily K L m) (f ∘ weilAdelicComparison K L m) →
        IsAdelicFactorization K S (fun i => φloc i ∘ localGLHomeomorph K (m * l) i)
          (glIntegralFamily K (m * l)) φ →
        (∀ i ∈ S, AreWeightedTransferMatching emb[i] ωloc[i] (Δ i) (μG i) (μH i) (φloc i) (floc i)) →
      ∀ (r : normOneSubgroup L Hₘ) (q : normOneSubgroup K Gₘₗ)
        (r' : GeneralLinear m L) (q' y : GeneralLinear (m * l) K),
        GeneralLinearGroupPoints.adelicHomeomorph L m r.val = AdelicGL.rational L m r' →
        GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q.val = AdelicGL.rational K (m * l) q' →
        restrictionEmbedding b m r' * y = y * q' →
        0 < m → IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ (dr : TwistedGeometricMeasures (rationalNormOneSubgroup L Hₘ) (MonoidHom.id _) r Measure.haar)
        (dq : TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ) (MonoidHom.id _) q Measure.haar),
        dr.term (fun x => ∫ a, f (positivePointMap L Hₘ TH iH a * x)
          ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH) =
        (c : ℂ) * dq.weightedTerm (ω.comp (normOneSubgroup K Gₘₗ).subtype)
          (fun x => ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x)
            ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG) := by
  classical
  let topology := generalLinearIntegralFamilyTopology.{u}
  let NH := weilHaarFactors K L m S hS topology μH (fun i hi => (hHaar i hi).2)
  let NG := glHaarFactors K L (m * l) S hS topology μG (fun i hi => (hHaar i hi).1)
  let c : ℝ := (NH.scalar : ℝ) / ((inductionWeilHaarScalar K L m : ℝ) * (NG.scalar : ℝ))
  refine ⟨c, div_pos (by exact_mod_cast NH.scalar_pos) (mul_pos
    (by exact_mod_cast inductionWeilHaarScalar_pos K L m) (by exact_mod_cast NG.scalar_pos)), ?_⟩
  intro f φ floc φloc hfloc hφloc hf hφ hLoc
  let P := weilAdelicComparison K L m
  have hφc : Continuous φ :=
    continuous_of_isAdelicFactorization K S _ ((topology K L (m * l)).2 S).2 _
      (fun i hi => (hφloc i hi).1.comp (localGLHomeomorph K (m * l) i).continuous) φ hφ
  have hfc' : Continuous (f ∘ P) :=
    continuous_of_isAdelicFactorization K S _ ((topology K L m).2 S).1 _
      (fun i hi => (hfloc i hi).1.comp (localPointsHomeomorph K L m i).continuous) _ hf
  have hfP : (f ∘ P) ∘ P.symm.toHomeomorph = f := by
    funext x
    change f (P (P.symm x)) = f x
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hfc : Continuous f := hfP ▸ hfc'.comp P.symm.continuous
  have hφcs : HasCompactSupport φ := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (isUniformlyIntegral_glIntegralFamily K (m * l))
      ?_ _ (fun i hi => (hφloc i hi).2.comp_homeomorph (localGLHomeomorph K (m * l) i).toHomeomorph)
      φ hφ
    rintro (a | v) hv
    · exact (hv (hS a)).elim
    · exact isCompact_glIntegralSubgroup K (m * l) v
  have hfcs' : HasCompactSupport (f ∘ P) := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (topology K L m).1 ?_ _
      (fun i hi => (hfloc i hi).2.comp_homeomorph (localPointsHomeomorph K L m i).toHomeomorph)
      _ hf
    rintro (a | v) hv
    · exact (hv (hS a)).elim
    · exact isCompact_localIntegralSubgroup K L m v
  have hfcs : HasCompactSupport f := hfP ▸ hfcs'.comp_homeomorph P.symm.toHomeomorph
  have hMatch (i : Place K) (hi : i ∈ S) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b i) m) (localCharacter ω i) (Δ i)
      (NG.coordinateMeasure (localGLHomeomorph K (m * l) i))
      (NH.coordinateMeasure (localPointsHomeomorph K L m i)) (φloc i) (floc i) := by
    rw [glHaarFactors_coordinateMeasure_of_mem K L (m * l) S hS topology μG _ hi,
      weilHaarFactors_coordinateMeasure_of_mem K L m S hS topology μH _ hi]
    exact hLoc i hi
  have hTail (v : Langlands.Global.FinitePlace K) (hv : Sum.inr v ∉ S) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m) (localCharacter ω (.inr v))
      (Δ (.inr v)) (NG.coordinateMeasure (localGLHomeomorph K (m * l) (.inr v)))
      (NH.coordinateMeasure (localPointsHomeomorph K L m (.inr v)))
      (glUnitTest K (m * l) v) (weilUnitTest K L m v) :=
    hUnit v hv _ _ inferInstance inferInstance
      (glCoordinateMeasure_unit K (m * l) S (N := NG) v hv)
      (weilCoordinateMeasure_unit K L m S (N := NH) v hv)
  intro r q r' q' y hr' hq' hy hm hreg dH dG
  unfold TwistedGeometricMeasures.term TwistedGeometricMeasures.weightedTerm
  refine inductionOrbitalTerm_matching b κ hκ ω hω r' hreg r hr' q q' y hq' hy dH dG _ _ (c : ℂ) ?_
  intro q₀ hq₀ d₀ hm₀ hω₀
  let := dH.rightInvariant
  let := dH.finiteOnCompacts
  let := dH.openPos
  let := d₀.rightInvariant
  let := d₀.finiteOnCompacts
  let := d₀.openPos
  have hrreg : IsRegularSemisimple r' := by
    have h := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ r' hreg).1 ⟨0, hσ.pos⟩
    simpa only [Fin.val_mk, pow_zero, entrywiseAut_one_apply] using h
  exact inductionAveragedOrbitalIntegral_matching b TH iH hiH IH eH hcH TG iG hiG IG eG hcG
    hm hS NH NG κ hκ ω hω hωc r' hreg hrreg r q₀ hr' hq₀
    (weilLocalComponent_of_rational K L m r.val r' hr')
    (glLocalComponent_of_rational K (m * l) q₀.val _ hq₀)
    Δ (hΔ r' hreg).1 (hΔ r' hreg).2 hΔinf f φ floc φloc hf hφ hfc hfcs hφc hφcs hMatch hTail
    dH.centralizer d₀.centralizer hm₀ dH.orbital dH.orbital_compatible d₀.orbital
    d₀.orbital_compatible hω₀

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 270000 in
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
    · obtain ⟨c, hc, hRelated⟩ := cyclicInductionRegularTermAtLevel K L l b m
        TH iH hiH IH eH hcH TG iG hiG IG eG hcG ω μG μH Δ σ κ S hσ hκ hωκ hωc
        (fun a => hS (hinf a)) (fun i _ => hμ i) hΔ hΔinf (fun v hv => hunit v (hunitAt S hS v hv))
      refine ⟨c, hc, ?_⟩
      rintro ⟨f, φ⟩ ⟨_, hLoc, hExp⟩
      obtain ⟨φloc, floc, hφc, hfc, hloc, ⟨v₀, hv₀, hφsupport, _⟩, hφfac, hffac⟩ := hLoc
      obtain ⟨w, v, hf, hφ, hfExp, hφExp, hZero⟩ := hExp
      change IsAdelicFactorization K S (fun i => φloc i ∘ localGLHomeomorph K (m * l) i)
        (glIntegralFamily K (m * l)) φ at hφfac
      change IsAdelicFactorization K S (fun i => floc i ∘ localPointsHomeomorph K L m i)
        (localIntegralFamily K L m) (f ∘ weilAdelicComparison K L m) at hffac
      have hPair := hRelated f φ floc φloc hfc hφc hffac hφfac hloc
      let fOne : normOneSubgroup L Hₘ → ℂ := fun x =>
        ∫ a, f (positivePointMap L Hₘ TH iH a * x)
          ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
      let φOne : normOneSubgroup K Gₘₗ → ℂ := fun x =>
        ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x)
          ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
      let ωOne := ω.comp (normOneSubgroup K Gₘₗ).subtype
      have compare := generalLinearInductionTraceFromExpansions K L σ l hσ b m TH iH hiH IH eH hcH
        TG iG hiG IG eG hcG ω hωc hω1 ωQ hωQ M hM f w hf hfExp φ v hφ hφExp (c : ℂ)
      have compareOnImage := compare (by
        intro r hr q _ r' q' y hr' hq' hy hEll dH dG
        change ((dH.rational Set.univ).toReal : ℂ) * orbitalIntegral r dH.orbital fOne =
          (c : ℂ) * dG.weightedTerm ωOne φOne
        by_cases hreg : IsRegularSemisimple (restrictionEmbedding b m r')
        · have hm : 0 < m := by
            rcases hEll with h | h
            · exact rank_pos_of_isRegularElliptic h
            · exact pos_of_mul_pos_left (rank_pos_of_isRegularElliptic h) (Nat.zero_le l)
          exact hPair r q r' q' y hr' hq' hy hm hreg dH dG
        · have hqnr : ¬ IsRegularSemisimple q' := by
            intro hqreg
            apply hreg
            apply (isRegularSemisimple_conj_iff y _).mp
            rwa [mul_assoc, hy, ← mul_assoc, inv_mul_cancel, one_mul]
          have hfOrbit : orbitalIntegral r dH.orbital fOne = 0 :=
            orbitalIntegral_eq_zero_of_forall r fOne (hZero r hr r' hr' hreg) dH.orbital
          have hφTerm : dG.weightedTerm ωOne φOne = 0 := by
            unfold TwistedGeometricMeasures.weightedTerm
            split
            · rename_i hωq
              have hφOrbit : weightedOrbitalIntegral ωOne q hωq dG.orbital φOne = 0 := by
                refine weightedOrbitalIntegral_eq_zero_of_forall q ωOne hωq φOne (fun x => ?_) dG.orbital
                exact glAverage_zero_on_nonregular_orbit K (m * l) hv₀ TG iG
                  ⟨IG, inferInstance, ⟨eG⟩⟩ _ φ φloc hφfac hφsupport q.val x.val q' hq' hqnr
              simp only [hφOrbit, mul_zero]
            · rfl
          simp only [hfOrbit, hφTerm, mul_zero])
      have hCompare := compareOnImage (by
        intro q _ q' hq' hEll hNone dq
        change dq.weightedTerm ωOne φOne = 0
        unfold TwistedGeometricMeasures.weightedTerm
        split
        · rename_i hωq
          have hκq (z : normOneSubgroup K Gₘₗ)
              (hz : z ∈ twistedCentralizer (MonoidHom.id _) q) :
              κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) z.val) = 1 := by
            apply Units.ext
            rw [← hωκ]
            exact congrArg Subtype.val (hωq z hz)
          obtain ⟨r', y, hy⟩ := exists_restrictionEmbedding_intertwiner hσ b m κ hκ q q' hq'
            (isRegularElliptic_of_finite_place K (m * l) v q' hEll) hκq
          exact (hNone r' y hy).elim
        · rfl) hZero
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
