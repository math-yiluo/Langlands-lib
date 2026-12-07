import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingProof
import Langlands.TraceFormula.GeneralLinearInductionTraceComparisonProof
import Langlands.TraceFormula.AdelicFactorizationEnlargement
import Langlands.TraceFormula.BoundedCharacterTraceComparison

/-!
# A comparison scalar for cyclic automorphic induction that does not depend on the level

For a cyclic extension `L/K` of number fields of degree `l`, a `K`-basis `b` of `L`,
`H = GL_m` over `L` and `G = GL_{ml}` over `K`, the global matching of orbital integrals
(`GeneralLinearInductionGlobalMatchingStatement`) gives, for every finite set `S` of places
and fixed local Haar measures, a scalar `c_S > 0` that compares the geometric sides of the two
simple trace formulas for all tests factorized at `S`. The comparison of the trace formulas
(`GeneralLinearInductionTraceComparisonStatement`) turns this into
`tr R_H(f) = l · c_S · tr (R_G(φ) ∘ M_ω)`.

This file removes the dependence of the scalar on `S`. A test factorized at `S` is also
factorized at every larger `S'`, with the characteristic functions of the integral subgroups
at the new places; these match by the fundamental lemma for the unit elements when the local
Haar measures give the integral subgroups volume one. So two tests can always be compared at a
common level, and `exists_common_pos_trace_scalar` gives one scalar for all levels containing
a starting level `S₀`. This is the induction counterpart of the base change argument in
`UniformMatchedConvolutionTrace`; see `CyclicInductionUniformTraceComparison.md`.
-/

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

/-- The subgroup `GL_n(O_v)` of `GL_n(K_v)` at a finite place `v` of `K` (the whole group at
an infinite place), as a set. -/
def glUnitSet (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    (i : Place K) → Set (GeneralLinear n (placeCompletion K i))
  | .inl _ => Set.univ
  | .inr v => (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring) :
        Set (GeneralLinear n (placeCompletion K (.inr v))))

/-- The subgroup `GL_n(O_{E_v})` of `GL_n(E_v)`, `E_v = K_v ⊗_K L`, at a finite place `v` of
`K` (the whole group at an infinite place), as a set. -/
def localUnitSet (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ) :
    (i : Place K) → Set (GeneralLinear n (LocalBaseChangeAlgebra K L i))
  | .inl _ => Set.univ
  | .inr v => (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) :
      Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v))))

section

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

theorem glUnitSet_indicator_comp (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    (fun p => (glUnitSet K n (.inr v)).indicator
        (1 : GeneralLinear n (placeCompletion K (.inr v)) → ℂ) (localGLEquiv K n (.inr v) p)) =
      ((glIntegralFamily K n (.inr v) : Set (PlaceGroupPoints K
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)) (.inr v)))).indicator 1 :=
  rfl

omit [NumberField L] in
theorem localUnitSet_indicator_comp (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    (fun p => (localUnitSet K L n (.inr v)).indicator
        (1 : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) → ℂ)
        (localPointsEquiv K L n (.inr v) p)) =
      ((localIntegralFamily K L n (.inr v) : Set (PlaceGroupPoints K
        (weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)))
          (.inr v)))).indicator 1 :=
  rfl

theorem continuous_glUnitSet_indicator (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    Continuous ((glUnitSet K n (.inr v)).indicator
      (1 : GeneralLinear n (placeCompletion K (.inr v)) → ℂ)) := by
  have hO : IsOpen (glUnitSet K n (.inr v)) :=
    Langlands.GeneralLinearGroup.isOpen_integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)
      (show IsOpen ((v.adicCompletionIntegers K : Set (v.adicCompletion K))) from
        Valued.isOpen_valuationSubring _)
  have hC : IsClosed (glUnitSet K n (.inr v)) :=
    Subgroup.isClosed_of_isOpen (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)) hO
  exact IsClopen.continuous_indicator ⟨hC, hO⟩ continuous_const

theorem hasCompactSupport_glUnitSet_indicator (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    HasCompactSupport ((glUnitSet K n (.inr v)).indicator
      (1 : GeneralLinear n (placeCompletion K (.inr v)) → ℂ)) := by
  have hO : IsOpen (glUnitSet K n (.inr v)) :=
    Langlands.GeneralLinearGroup.isOpen_integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)
      (show IsOpen ((v.adicCompletionIntegers K : Set (v.adicCompletion K))) from
        Valued.isOpen_valuationSubring _)
  exact HasCompactSupport.intro'
    (Langlands.GeneralLinearGroup.isCompact_integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)
      (Langlands.Global.isCompact_adicCompletionIntegers K v))
    (Subgroup.isClosed_of_isOpen (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)) hO)
    fun _ hx => Set.indicator_of_notMem hx _

omit [NumberField L] in
theorem continuous_localUnitSet_indicator (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    Continuous ((localUnitSet K L n (.inr v)).indicator
      (1 : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) → ℂ)) := by
  have hO : IsOpen (localUnitSet K L n (.inr v)) :=
    Langlands.GeneralLinearGroup.isOpen_integralSubgroup (Fin n) (localIntegers K L v)
      (isOpen_localIntegers K L v)
  have hC : IsClosed (localUnitSet K L n (.inr v)) :=
    Subgroup.isClosed_of_isOpen
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)) hO
  exact IsClopen.continuous_indicator ⟨hC, hO⟩ continuous_const

omit [NumberField L] in
theorem hasCompactSupport_localUnitSet_indicator (n : ℕ) (v : Langlands.Global.FinitePlace K) :
    HasCompactSupport ((localUnitSet K L n (.inr v)).indicator
      (1 : GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)) → ℂ)) := by
  have hO : IsOpen (localUnitSet K L n (.inr v)) :=
    Langlands.GeneralLinearGroup.isOpen_integralSubgroup (Fin n) (localIntegers K L v)
      (isOpen_localIntegers K L v)
  exact HasCompactSupport.intro'
    (Langlands.GeneralLinearGroup.isCompact_integralSubgroup (Fin n) (localIntegers K L v)
      (isCompact_localIntegers K L v))
    (Subgroup.isClosed_of_isOpen
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)) hO)
    fun _ hx => Set.indicator_of_notMem hx _

end

/-- A uniform positive scalar from scalars attached to finite levels, when tests at a level
are tests at every larger level. -/
theorem exists_uniform_pos_scalar_of_levels {Idx : Type*} [DecidableEq Idx] {X : Type*}
    (Test : Finset Idx → X → Prop)
    (hmono : ∀ S S' : Finset Idx, S ⊆ S' → ∀ x, Test S x → Test S' x)
    (Ok : X → Prop) (tH tG : X → ℂ)
    (hlev : ∀ S, ∃ c : ℝ, 0 < c ∧ ∀ x, Test S x → Ok x ∧ tH x = c * tG x) :
    ∃ c : ℝ, 0 < c ∧ ∀ S x, Test S x → Ok x ∧ tH x = c * tG x := by
  let T := {p : Finset Idx × X // Test p.1 p.2}
  have hpair (p q : T) : ∃ c : ℝ, 0 < c ∧
      tH p.1.2 = c * tG p.1.2 ∧ tH q.1.2 = c * tG q.1.2 := by
    obtain ⟨c, hc, h⟩ := hlev (p.1.1 ∪ q.1.1)
    exact ⟨c, hc, (h _ (hmono _ _ Finset.subset_union_left _ p.2)).2,
      (h _ (hmono _ _ Finset.subset_union_right _ q.2)).2⟩
  obtain ⟨c, hc, h⟩ := exists_common_pos_trace_scalar (fun p : T => tH p.1.2)
    (fun p : T => tG p.1.2) hpair
  refine ⟨c, hc, fun S x hx => ⟨?_, h ⟨(S, x), hx⟩⟩⟩
  obtain ⟨_, _, h'⟩ := hlev S
  exact (h' x hx).1

section Levels

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin l) K L) (m : ℕ)
  (hPDL : ParabolicDynamicStatement.{u}) (hPDK : ParabolicDynamicStatement.{u})
  (hH : IsConnectedReductive Hₘ)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH))
  [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH]
  (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
  [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
  (hG : IsConnectedReductive Gₘₗ)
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

/-- The tests of the comparison at the finite level `S`, with an arbitrary conclusion `C` on
`f = f₁ * f₂` and `φ = φ₁ * φ₂`: local functions `φ_i`, `f_i` at the places of `S` that are
continuous with compact support and match for `ι_i`, `ω_i`, `Δ_i`, `μG i` and `μH i`, and
have regular semisimple support at one finite place of `S`; convolutions `f` and `φ` of
Hilbert–Schmidt functions with cuspidal second factor that are regular elliptic on their
supports at a finite place `w` of `L` and `v` of `K`; the factorizations of `φ` and of `f`
(read on `Res_{L/K} GL_m (𝔸_K)`) at `S` by these local functions and the integral subgroups;
and the vanishing of the average `f¹` on the conjugates of the rational elements whose image
in `GL_{ml}(K)` is not regular semisimple. -/
def CyclicInductionLevelTests (S : Finset (Place K))
    (C : (AdelicGroupPoints L Hₘ → ℂ) → (AdelicGroupPoints K Gₘₗ → ℂ) → Prop) : Prop :=
  ∀ (φloc : (i : Place K) → GeneralLinear (m * l) (placeCompletion K i) → ℂ)
    (floc : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ),
    (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) →
    (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) →
    (∀ i ∈ S, AreWeightedTransferMatching emb[i] ωloc[i] (Δ i) (μG i) (μH i) (φloc i)
      (floc i)) →
    (∃ v₀ : Langlands.Global.FinitePlace K, (Sum.inr v₀ : Place K) ∈ S ∧
      (∀ g : GeneralLinear (m * l) (placeCompletion K (.inr v₀)),
        φloc (.inr v₀) g ≠ 0 → IsRegularSemisimple g) ∧
      (∀ h : GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v₀)),
        floc (.inr v₀) h ≠ 0 → IsRegularSemisimple (emb[.inr v₀] h))) →
    ∀ f₁ f₂ : C_c(AdelicGroupPoints L Hₘ, ℂ),
      (∀ h₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints L Hₘ)),
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction L Hₘ hPDL hH TH iH hiH IH eH hcH
          Measure.haar f₁ h₁)) →
      (∀ h₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints L Hₘ)),
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction L Hₘ hPDL hH TH iH hiH IH eH hcH
          Measure.haar f₂ h₂)) →
      (∀ (P : ProperRationalParabolic Hₘ) (x y : AdelicGroupPoints L Hₘ),
        ∫ n, f₂ (x * (n : AdelicGroupPoints L Hₘ) * y)
          ∂properParabolicHaarMeasure L Hₘ hPDL hH P = 0) →
    let f : AdelicGroupPoints L Hₘ → ℂ := fun g =>
      ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂(Measure.haar : Measure (AdelicGroupPoints L Hₘ))
    ∀ w : Langlands.Global.FinitePlace L,
      (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection L m w
        (AdelicGL.finite L m (GeneralLinearGroupPoints.adelicHomeomorph L m g)))) →
    ∀ φ₁ φ₂ : C_c(AdelicGroupPoints K Gₘₗ, ℂ),
      (∀ h₁ : Integrable φ₁ (Measure.haar : Measure (AdelicGroupPoints K Gₘₗ)),
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K Gₘₗ hPDK hG TG iG hiG IG eG hcG
          Measure.haar φ₁ h₁)) →
      (∀ h₂ : Integrable φ₂ (Measure.haar : Measure (AdelicGroupPoints K Gₘₗ)),
        IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K Gₘₗ hPDK hG TG iG hiG IG eG hcG
          Measure.haar φ₂ h₂)) →
      (∀ (P : ProperRationalParabolic Gₘₗ) (x y : AdelicGroupPoints K Gₘₗ),
        ∫ n, φ₂ (x * (n : AdelicGroupPoints K Gₘₗ) * y)
          ∂properParabolicHaarMeasure K Gₘₗ hPDK hG P = 0) →
    let φ : AdelicGroupPoints K Gₘₗ → ℂ := fun g =>
      ∫ a, φ₁ a * φ₂ (a⁻¹ * g) ∂(Measure.haar : Measure (AdelicGroupPoints K Gₘₗ))
    ∀ v : Langlands.Global.FinitePlace K,
      (∀ g ∈ tsupport φ, IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
        (AdelicGL.finite K (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g)))) →
    IsAdelicFactorization K S (fun i p => φloc i (localGLEquiv K (m * l) i p))
      (glIntegralFamily K (m * l)) φ →
    IsAdelicFactorization K S (fun i p => floc i (localPointsEquiv K L m i p))
      (localIntegralFamily K L m) (fun g => f (ΦH g)) →
    let fOne : normOneSubgroup L Hₘ → ℂ := fun x =>
      ∫ a, f (positivePointMap L Hₘ TH iH a * x)
        ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
    (∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ r' : GL (Fin m) L,
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' →
      ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ x : normOneSubgroup L Hₘ, fOne (x⁻¹ * r * x) = 0) →
    C f φ

variable (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG) →L[ℂ]
    Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG))

/-- The trace identity `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`, with the integrability of `f` and
`φ` and the trace class property of the two operators. -/
def CyclicInductionTraceIdentity (c : ℝ) (f : AdelicGroupPoints L Hₘ → ℂ)
    (φ : AdelicGroupPoints K Gₘₗ → ℂ) : Prop :=
  ∃ (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints L Hₘ)))
    (hφ : Integrable φ (Measure.haar : Measure (AdelicGroupPoints K Gₘₗ))),
    IsTraceClass (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH Measure.haar f hf) ∧
    IsTraceClass
      ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG Measure.haar φ hφ).comp M) ∧
    operatorTrace (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH Measure.haar f hf) =
      (l : ℂ) * (c : ℂ) *
        operatorTrace ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG Measure.haar
          φ hφ).comp M)

/-- Tests at a level `S'` give tests at a smaller level `S` containing the infinite places
when the characteristic functions of the integral subgroups match at the finite places outside
`S`: pad the local functions at the places of `S' \ S` by these characteristic functions. -/
theorem cyclicInductionLevelTests_of_subset {S S' : Finset (Place K)}
    (hinf : ∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S)
    (hunit : ∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
      AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) (μG (.inr v))
        (μH (.inr v)) ((glUnitSet K (m * l) (.inr v)).indicator 1)
        ((localUnitSet K L m (.inr v)).indicator 1))
    (hSS' : S ⊆ S')
    {C : (AdelicGroupPoints L Hₘ → ℂ) → (AdelicGroupPoints K Gₘₗ → ℂ) → Prop}
    (h : CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG IG eG
      hcG ω μG μH Δ S' C) :
    CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG IG eG
      hcG ω μG μH Δ S C := by
  classical
  intro φloc floc hφc hfc hmatch hv₀ f₁ f₂ hf₁ hf₂ hfP f w hfEll φ₁ φ₂ hφ₁ hφ₂ hφP φ v hφEll
    hφfac hffac fOne hZero
  let φpad : (i : Place K) → GeneralLinear (m * l) (placeCompletion K i) → ℂ := fun i =>
    if i ∈ S then φloc i else (glUnitSet K (m * l) i).indicator 1
  let fpad : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ := fun i =>
    if i ∈ S then floc i else (localUnitSet K L m i).indicator 1
  have hfin (i : Place K) (hi : i ∉ S) : ∃ v : Langlands.Global.FinitePlace K, i = .inr v := by
    cases i with
    | inl a => exact absurd (hinf a) hi
    | inr v => exact ⟨v, rfl⟩
  refine h φpad fpad ?_ ?_ ?_ ?_ f₁ f₂ hf₁ hf₂ hfP w hfEll φ₁ φ₂ hφ₁ hφ₂ hφP v hφEll ?_ ?_ hZero
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [φpad, hi, ↓reduceIte] using hφc i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simp only [φpad, hi, ↓reduceIte]
      exact ⟨continuous_glUnitSet_indicator _ v, hasCompactSupport_glUnitSet_indicator _ v⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [fpad, hi, ↓reduceIte] using hfc i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simp only [fpad, hi, ↓reduceIte]
      exact ⟨continuous_localUnitSet_indicator _ v, hasCompactSupport_localUnitSet_indicator _ v⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [φpad, fpad, hi, ↓reduceIte] using hmatch i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simpa only [φpad, fpad, hi, ↓reduceIte] using hunit v hi
  · obtain ⟨v₀, hv₀S, hφv₀, hfv₀⟩ := hv₀
    refine ⟨v₀, hSS' hv₀S, ?_, ?_⟩
    · simpa only [φpad, hv₀S, ↓reduceIte] using hφv₀
    · simpa only [fpad, hv₀S, ↓reduceIte] using hfv₀
  · refine hφfac.of_subset hSS' (fun i hi => ?_) (fun i _ hi => ?_)
    · funext p
      simp only [φpad, hi, ↓reduceIte]
    · obtain ⟨v, rfl⟩ := hfin i hi
      funext p
      simp only [φpad, hi, ↓reduceIte]
      exact congrFun (glUnitSet_indicator_comp (m * l) v) p
  · refine hffac.of_subset hSS' (fun i hi => ?_) (fun i _ hi => ?_)
    · funext p
      simp only [fpad, hi, ↓reduceIte]
    · obtain ⟨v, rfl⟩ := hfin i hi
      funext p
      simp only [fpad, hi, ↓reduceIte]
      exact congrFun (localUnitSet_indicator_comp m v) p

variable (σ : L ≃ₐ[K] L) (κ : HeckeCharacter K)
  (ωQ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)

/-- At a fixed level `S` containing the infinite places, with Haar measures at the places of
`S` and the fundamental lemma for the unit elements outside `S`, global matching and the
comparison of the trace formulas give one scalar `c > 0` with
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M)` for all tests at level `S`. -/
theorem cyclicInductionLevelTraceComparison (hσ : IsCyclicAlgebra σ l)
    (hκ : κ.HasNormKernel L)
    (hωκ : ∀ g : AdelicGroupPoints K Gₘₗ, (ω g : ℂ) =
      (κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) :
        ℂ))
    (hωc : Continuous ω) (hω1 : ∀ g ∈ positiveRationalSubgroup K Gₘₗ TG iG, ω g = 1)
    (hωQ : ∀ g : AdelicGroupPoints K Gₘₗ,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup K Gₘₗ TG iG) g) = (ω g : ℂ))
    (hM : ∀ ψ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG),
      (M ψ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)
        =ᵐ[positiveRationalQuotientHaarMeasure K Gₘₗ TG iG] fun x => ωQ x * ψ x)
    (S : Finset (Place K))
    (hinf : ∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S)
    (hμ : ∀ i ∈ S, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure)
    (hΔ : ∀ r' : GL (Fin m) L, IsRegularSemisimple (restrictionEmbedding b m r') →
      (Function.mulSupport fun i => Δ i (rat[i] r')).Finite ∧ ∏ᶠ i, Δ i (rat[i] r') = 1)
    (hΔinf : ∀ (a : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl a))ˣ)
      (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a))),
      Δ (.inl a) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl a))
          (LocalBaseChangeAlgebra K L (.inl a))).toMonoidHom (z * z)) * x) = Δ (.inl a) x)
    (hunit : ∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
      ∀ (μGv : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
        (μHv : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
        μGv.IsHaarMeasure → μHv.IsHaarMeasure →
        μGv (glUnitSet K (m * l) (.inr v)) = 1 → μHv (localUnitSet K L m (.inr v)) = 1 →
        AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) μGv μHv
          ((glUnitSet K (m * l) (.inr v)).indicator 1)
          ((localUnitSet K L m (.inr v)).indicator 1)) :
    ∃ c : ℝ, 0 < c ∧ CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG
      iG hiG IG eG hcG ω μG μH Δ S (CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG
        hiG IG eG hcG M c) := by
  obtain ⟨c, hc, hmatch⟩ := generalLinearInductionGlobalMatching K L σ l hσ b m TH iH hiH IH eH
    hcH TG iG hiG IG eG hcG κ hκ ω hωκ S hinf μG μH hμ Δ hΔ hΔinf hunit
  refine ⟨c, hc, ?_⟩
  intro φloc floc hφc hfc hloc hv₀ f₁ f₂ hf₁ hf₂ hfP f w hfEll φ₁ φ₂ hφ₁ hφ₂ hφP φ v hφEll
    hφfac hffac fOne hZero
  obtain ⟨hA, hB⟩ := hmatch φloc floc hφc hfc hloc hv₀ φ f hφfac hffac w v
  exact generalLinearInductionTraceComparison.{u, u} K L σ l hσ b m hPDL hPDK hH TH iH hiH IH eH
    hcH hG TG iG hiG IG eG hcG ω hωc hω1 ωQ hωQ M hM f₁ f₂ hf₁ hf₂ hfP w hfEll φ₁ φ₂ hφ₁ hφ₂
    hφP v hφEll (c : ℂ) hA hB hZero

/-- The uniform comparison: with Haar measures at all places that give the integral subgroups
volume one outside a level `S₀` containing the infinite places, and the fundamental lemma for
the unit elements outside `S₀`, one scalar `c > 0` gives `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`
for the tests at every level `S ⊇ S₀`. -/
def CyclicInductionUniformTraceComparisonStatement (S₀ : Finset (Place K)) : Prop :=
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
      CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG IG eG
        hcG ω μG μH Δ S (CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG
          eG hcG M c)

/-- Proof of `CyclicInductionUniformTraceComparisonStatement`: the level scalars of
`cyclicInductionLevelTraceComparison` agree on tests compared at a common level, by padding
(`cyclicInductionLevelTests_of_subset`) and `exists_uniform_pos_scalar_of_levels`. -/
theorem cyclicInductionUniformTraceComparison (S₀ : Finset (Place K)) :
    CyclicInductionUniformTraceComparisonStatement K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG
      TG iG hiG IG eG hcG ω μG μH Δ M σ κ ωQ S₀ := by
  intro hσ hκ hωκ hωc hω1 hωQ hM hinf hμ hvol hΔ hΔinf hunit
  classical
  let Tests := CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG
    IG eG hcG ω μG μH Δ
  let X := (AdelicGroupPoints L Hₘ → ℂ) × (AdelicGroupPoints K Gₘₗ → ℂ)
  let Test (S : Finset (Place K)) (x : X) : Prop := S₀ ⊆ S ∧ ∀ C, Tests S C → C x.1 x.2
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
    rintro S S' hSS' x ⟨hS, hx⟩
    refine ⟨hS.trans hSS', fun C hC => hx C ?_⟩
    exact cyclicInductionLevelTests_of_subset K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG
      iG hiG IG eG hcG ω μG μH Δ (fun a => hS (hinf a))
      (fun v hv => hunit v (hunitAt S hS v hv) (μG (.inr v)) (μH (.inr v)) (hμ _).1 (hμ _).2
        (hvol v (hunitAt S hS v hv)).1 (hvol v (hunitAt S hS v hv)).2) hSS' hC
  have hlev : ∀ S, ∃ c : ℝ, 0 < c ∧ ∀ x, Test S x → Ok x ∧ tH x = c * tG x := by
    intro S
    by_cases hS : S₀ ⊆ S
    · obtain ⟨c, hc, hC⟩ := cyclicInductionLevelTraceComparison K L l b m hPDL hPDK hH TH iH
        hiH IH eH hcH hG TG iG hiG IG eG hcG ω μG μH Δ M σ κ ωQ hσ hκ hωκ hωc hω1 hωQ hM S
        (fun a => hS (hinf a)) (fun i _ => hμ i) hΔ hΔinf
        (fun v hv => hunit v (hunitAt S hS v hv))
      refine ⟨c, hc, fun x hx => ?_⟩
      obtain ⟨hf, hφ, h1, h2, h3⟩ := hx.2 _ hC
      refine ⟨⟨hf, hφ, h1, h2⟩, ?_⟩
      simp only [tH, tG, hf, hφ, ↓reduceDIte]
      rw [h3]
      ring
    · exact ⟨1, one_pos, fun x hx => absurd hx.1 hS⟩
  obtain ⟨c, hc, h⟩ := exists_uniform_pos_scalar_of_levels Test hmono Ok tH tG hlev
  refine ⟨c, hc, fun S hS => ?_⟩
  intro φloc floc hφc hfc hloc hv₀ f₁ f₂ hf₁ hf₂ hfP f w hfEll φ₁ φ₂ hφ₁ hφ₂ hφP φ v hφEll
    hφfac hffac fOne hZero
  have hx : Test S (f, φ) := ⟨hS, fun C hC => hC φloc floc hφc hfc hloc hv₀ f₁ f₂ hf₁ hf₂ hfP w
    hfEll φ₁ φ₂ hφ₁ hφ₂ hφP v hφEll hφfac hffac hZero⟩
  obtain ⟨⟨hf, hφ, h1, h2⟩, h3⟩ := h S _ hx
  refine ⟨hf, hφ, h1, h2, ?_⟩
  simp only [tH, tG, hf, hφ, ↓reduceDIte] at h3
  rw [h3]
  ring

end Levels

end Langlands.TraceFormula
