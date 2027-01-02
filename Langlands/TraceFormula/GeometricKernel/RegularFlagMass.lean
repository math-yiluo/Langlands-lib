import Langlands.TraceFormula.GeometricKernel.RegularUnfolding
import Langlands.TraceFormula.GeometricKernel.KernelGrowthBound

/-! # Absolute bounds on the rational orbit of a regular element -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer ArthurParabolicSpaces AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "Z" => canonicalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "dₛ" => Subtype.val (regularPoint s)
local notation "Λ" => rationalStabilizer θ (dₛ)
local notation "Q" => LeftCosetSpace (Λ)
local notation "πₛ" => LeftCosetSpace.mk (Λ)
local notation "u" => flagSummand D.reductive D.maximal D.reflections b D.iwasawa D.restriction

local notation "μ" => rationalOrbitMeasure θ (dₛ)

/-- Absolute mass after combining the flag signs at each point of the
rational orbit and taking the positive-centre average. -/
def regularFlagMass (f : A → ℂ) (p : V D.torus) : ℝ :=
  ∫ q : Q, ‖u p 1 f (dₛ) q.out.val‖ ∂μ

theorem norm_regularFlag_le (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) :
    ‖D.regularFlag b ω s f p‖ ≤ D.regularFlagMass b s f p := by
  unfold regularFlag flagIntegral regularFlagMass
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [flagSummand,orbitSummand,norm_mul,Circle.norm_coe]

include hθ hb

set_option maxHeartbeats 1200000 in
/-- The constant is uniform over all continuous tests on the given compact
region. It uses the rational quotient only. -/
theorem regularFlagMass_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : A → ℂ, Function.support f ⊆ Ω → ∀ r : ℝ, 0 ≤ r →
      (∀ a ∈ Ω, ‖f a‖ ≤ r) → D.regularFlagMass b s f p ≤ R * r := by
  let : IsLocallyFiniteMeasure (μ) :=
    LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure _ (isDiscrete_rationalStabilizer θ (dₛ))
  obtain ⟨Y,hY,hy⟩ := D.regularFlagRegion_cover b hθ hb s p hΩ
  have hC := hY.image (LeftCosetSpace.continuous_mk (Λ))
  have hY' := hY.image (continuous_subtype_val (p := fun x : A => x ∈ H))
  obtain ⟨B,hB⟩ := flagWeight_compact_bound D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction p _ hY'
  obtain ⟨M,hM,hm⟩ := KernelGrowthBound.norm_centralAverage_le D.reductive hΩ
  let C := πₛ '' Y
  refine ⟨max B 0 * M * (μ).real C,
    mul_nonneg (mul_nonneg (le_max_right _ _) hM) measureReal_nonneg,?_⟩
  intro f hf r hr hsup
  let g := fun q : Q => u p 1 f (dₛ) q.out.val
  have hsup' : ∀ x, ‖f x‖ ≤ r := by
    intro x
    by_cases hx : f x = 0
    · rw [hx,norm_zero]; exact hr
    exact hsup x (hf hx)
  have hs : Function.support g ⊆ C := by
    intro q hq
    obtain ⟨z,hz,hz'⟩ := orbitSummand_active hf (right_ne_zero_of_mul hq)
    exact hy ⟨left_ne_zero_of_mul hq,z,hz,by rwa [rationalOrbitMap_out]⟩
  have hbd (q : Q) (hq : q ∈ C) : ‖‖g q‖‖ ≤ max B 0 * (M * r) := by
    obtain ⟨x,hx,rfl⟩ := hq
    have hx' : x.val ∈ (fun x : H => x.val) '' Y := ⟨x,hx,rfl⟩
    have hg : g (πₛ x) = u p 1 f (dₛ) x.val := by
      refine LeftCosetSpace.apply_out_mk (Λ) (f := fun y : H => u p 1 f (dₛ) y.val) ?_ x
      exact fun a ha y => flagSummand_invariant D.reductive D.maximal D.generic D.reflections b
        D.iwasawa D.restriction hb (ω := 1) (fun _ _ => rfl) p f ⟨a,ha⟩ y
    rw [hg,norm_norm,flagSummand,orbitSummand,norm_mul,norm_mul,Circle.norm_coe,one_mul]
    exact mul_le_mul ((hB (dₛ) _ hx').trans (le_max_left _ _)) (hm f r hf hsup' _)
      (norm_nonneg _) (le_max_right _ _)
  have hz : ∀ q ∉ C, ‖g q‖ = 0 := fun q hq =>
    norm_eq_zero.mpr (Classical.byContradiction fun h => hq (hs h))
  change (∫ q, ‖g q‖ ∂μ) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const hC.measure_lt_top
    hbd).trans (le_of_eq (by ring)))

/-- Character-uniform estimate for the actual integrated regular term. -/
theorem integrated_regularFlag_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      (∀ a ∈ Z, ω a = 1) → ∀ f : tests F G, Function.support f.val ⊆ Ω →
      ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f.val a‖ ≤ r) →
      ‖D.integrated b ω (regularClass s).val f.val p‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := D.regularFlagMass_bound b hθ hb s p hΩ
  refine ⟨R,hR,fun ω hω hΓ hZ f hf r hr hsup => ?_⟩
  rw [(D.integrated_regularFlag_all b hθ hb s hω hΓ hZ f p).2.2.2]
  exact (D.norm_regularFlag_le b s ω f.val p).trans (h f.val hf r hr hsup)

end Langlands.TraceFormula.Ordinary.Truncation.Data
