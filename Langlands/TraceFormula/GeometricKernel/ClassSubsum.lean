import Langlands.TraceFormula.GeometricKernel.FixedExpansion

/-! # Subsets of geometric classes and uniform finite support -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "d₀" => Nat.card (Orbit b.perm)

include hθ hb in
set_option maxHeartbeats 1100000 in
/-- A single finite set handles all admissible characters, the indicated
compact region of tests and the entire parameter space. -/
theorem uniform_class_support {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ S : Finset (Classes θ), ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      (∀ a ∈ Z, ω a = 1) → ∀ f : tests F G, Function.support f.val ⊆ Ω →
      ∀ o : Classes θ, o ∉ S → D.integrated b ω o.val f.val = 0 := by
  obtain ⟨C,T₁,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,S,hS⟩ := fixedConvergence F G D.reductive D.torus D.i D.maximal D.ν D.generic
    D.reflections θ hθ b hb D.K D.iwasawa D.restriction C T₁ hCK hcov hrel Ω hΩ
  refine ⟨S,fun ω hω hΓ hZ f hf o ho => ?_⟩
  have hz : D.chamber.Continues d₀ (D.integrated b ω o.val f.val) 0 := by
    refine ⟨Submodule.zero_mem _,c,fun t ht => ?_⟩
    have he := (hS ω hω hΓ hZ f.val f.property hf t (fun a ha => ht ⟨a,ha⟩)).2.1 o ho
    simp only [integrated,he,Pi.zero_apply,integral_zero]
  exact (D.continued_eq_integrated b hθ hb hω hΓ hZ (.inr ⟨o,rfl⟩) f).symm.trans hz.polynomial_eq

/-- The contribution of an arbitrary collection of geometric classes. -/
def classSubsum (ω : A →* Circle) (U : Set (Classes θ)) (f : A → ℂ) (p : V D.torus) : ℂ :=
  ∑' o : Classes θ, if o ∈ U then D.integrated b ω o.val f p else 0

/-- Sum of absolute values of the class contributions in the given collection. -/
def classVariation (ω : A →* Circle) (U : Set (Classes θ)) (f : A → ℂ) (p : V D.torus) : ℝ :=
  ∑' o : Classes θ, if o ∈ U then ‖D.integrated b ω o.val f p‖ else 0

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)

theorem classSubsum_eq_sum (U : Set (Classes θ)) (f : A → ℂ) (p : V D.torus)
    {S : Finset (Classes θ)} (hs : ∀ o : Classes θ, o ∉ S → D.integrated b ω o.val f = 0) :
    D.classSubsum b ω U f p = ∑ o ∈ S with o ∈ U, D.integrated b ω o.val f p := by
  rw [classSubsum,Finset.sum_filter]
  exact tsum_eq_sum fun o ho => by simp only [hs o ho,Pi.zero_apply,ite_self]

theorem classVariation_eq_sum (U : Set (Classes θ)) (f : A → ℂ) (p : V D.torus)
    {S : Finset (Classes θ)} (hs : ∀ o : Classes θ, o ∉ S → D.integrated b ω o.val f = 0) :
    D.classVariation b ω U f p = ∑ o ∈ S with o ∈ U, ‖D.integrated b ω o.val f p‖ := by
  rw [classVariation,Finset.sum_filter]
  exact tsum_eq_sum fun o ho => by simp only [hs o ho,Pi.zero_apply,norm_zero,ite_self]

include hθ hb hω hΓ hZ

theorem summable_classSubsum (U : Set (Classes θ)) (f : tests F G) (p : V D.torus) :
    Summable (fun o : Classes θ => if o ∈ U then D.integrated b ω o.val f.val p else 0) := by
  obtain ⟨S,hS⟩ := D.uniform_class_support b hθ hb f.property.2.1
  have hs := hS ω hω hΓ hZ f (subset_tsupport _)
  exact summable_of_ne_finset_zero (s := S) fun o ho => by simp [hs o ho]

theorem norm_classSubsum_le (U : Set (Classes θ)) (f : tests F G) (p : V D.torus) :
    ‖D.classSubsum b ω U f.val p‖ ≤ D.classVariation b ω U f.val p := by
  obtain ⟨S,hS⟩ := D.uniform_class_support b hθ hb f.property.2.1
  have hs := hS ω hω hΓ hZ f (subset_tsupport _)
  rw [D.classSubsum_eq_sum b U _ p hs,D.classVariation_eq_sum b U _ p hs]
  exact norm_sum_le _ _

theorem classSubsum_add_compl (U : Set (Classes θ)) (f : tests F G) (p : V D.torus) :
    D.classSubsum b ω U f.val p + D.classSubsum b ω Uᶜ f.val p = D.integrated b ω Set.univ f.val p := by
  obtain ⟨S,hS⟩ := D.integrated_class_sum b hθ hb hω hΓ hZ _ f.property.2.1
  obtain ⟨hs,he⟩ := hS f (subset_tsupport _)
  rw [D.classSubsum_eq_sum b U _ p hs,D.classSubsum_eq_sum b Uᶜ _ p hs,← he,Finset.sum_apply]
  simpa only [Set.mem_compl_iff] using Finset.sum_filter_add_sum_filter_not S (fun o => o ∈ U)
    (fun o => D.integrated b ω o.val f.val p)

set_option maxHeartbeats 900000 in
theorem classSubsum_polynomial (U : Set (Classes θ)) (f : tests F G) :
    D.classSubsum b ω U f.val ∈ polynomialFunctions (V D.torus) (d₀) := by
  obtain ⟨S,hS⟩ := D.uniform_class_support b hθ hb f.property.2.1
  have hs := hS ω hω hΓ hZ f (subset_tsupport _)
  have he : D.classSubsum b ω U f.val = ∑ o ∈ S with o ∈ U, D.integrated b ω o.val f.val := by
    funext p
    rw [Finset.sum_apply,D.classSubsum_eq_sum b U _ p hs]
  rw [he]
  exact Submodule.sum_mem _ fun o _ =>
    (D.integrated_polynomial b hθ hb hω hΓ hZ (.inr ⟨o,rfl⟩) f).2.1

/-- At every parameter a collection of classes defines a linear functional
on the adelic test space. -/
def classFunctional (U : Set (Classes θ)) (p : V D.torus) : tests F G →ₗ[ℂ] ℂ where
  toFun f := D.classSubsum b ω U f.val p
  map_add' f g := by
    unfold classSubsum
    rw [← (D.summable_classSubsum b hθ hb hω hΓ hZ U f p).tsum_add
      (D.summable_classSubsum b hθ hb hω hΓ hZ U g p)]
    refine tsum_congr fun o => ?_
    by_cases ho : o ∈ U
    · simp only [ite_eq_left ho]
      have h := D.integralFunctional_apply b hθ hb hω hΓ hZ (.inr ⟨o,rfl⟩) p
      rw [← h,← h,← h,map_add]
    · simp only [ite_eq_right ho,add_zero]
  map_smul' c f := by
    change D.classSubsum b ω U (c • f).val p = c • D.classSubsum b ω U f.val p
    unfold classSubsum
    rw [← (D.summable_classSubsum b hθ hb hω hΓ hZ U f p).tsum_const_smul c]
    refine tsum_congr fun o => ?_
    by_cases ho : o ∈ U
    · simp only [ite_eq_left ho]
      have h := D.integralFunctional_apply b hθ hb hω hΓ hZ (.inr ⟨o,rfl⟩) p
      rw [← h,← h,map_smul]
    · simp only [ite_eq_right ho,smul_zero]

end Langlands.TraceFormula.Ordinary.Truncation.Data
