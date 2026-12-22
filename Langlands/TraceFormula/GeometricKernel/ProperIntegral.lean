import Langlands.TraceFormula.GeometricKernel.IntermediateDiagonal

/-! # Integration of the sum over proper intermediate parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G

variable {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : AdelicGroupPoints F G →* Circle)

/-- Sum over all proper intermediate indices evaluated on a quotient representative. -/
def properSum (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) (q : Q) : ℂ :=
  properDiagonal D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
    t ω f s z (q.out : A)

/-- Integral of the proper sum before polynomial continuation. -/
def properIntegral (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) : ℂ :=
  ∫ q, D.properSum b ω s f z t q ∂μ

variable {D b ω} {d : ℕ} {s : Set (AdelicGroupPoints F G)}

namespace HasExpansion

variable (h : D.HasExpansion b ω d) (hcut : CutoffBoundsStatement)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

include h hcut in
/-- Uniform descent and integrability of the proper sum. -/
theorem properSum_integrable {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    ∃ c : ℝ, ∀ f : tests F G, Function.support f.val ⊆ Ω → ∀ z ∈ U,
    ∀ s : Set A, s = Set.univ ∨ (∃ O : Classes θ, s = O.val) →
    ∀ t, D.chamber.Deep c t →
      (∀ x : A, D.properSum b ω s f.val z t (LeftCosetSpace.mk Γ x) =
        properDiagonal D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
          t ω f.val s z x) ∧
      Integrable (D.properSum b ω s f.val z t) μ ∧
      D.properIntegral b ω s f.val z t =
        D.shiftedIntegral b ω s f.val z t - D.integrated b ω s f.val t := by
  obtain ⟨c, hc⟩ := h.shifted_integrable hΩ (hU.insert 1)
  refine ⟨c, ?_⟩
  intro f hf z hz s hs t ht
  obtain ⟨hzq, hzint, _⟩ := hc f hf z (Set.mem_insert_of_mem _ hz) s hs t ht
  obtain ⟨h1q, h1int, _⟩ := hc f hf 1 (Set.mem_insert _ _) s hs t ht
  have he := shiftedDiagonal_sub_eq_proper D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hcut t ω f.val s z
  have h1 := shiftedDiagonal_of_mem D.reductive D.maximal D.reflections b D.iwasawa
    D.restriction t ω f.val s (D.K.one_mem)
  have hcq : D.properSum b ω s f.val z t =
      D.shifted b ω s f.val z t - D.shifted b ω s f.val 1 t := by
    funext q
    simp only [properSum, Pi.sub_apply, shifted, h1, he]
  refine ⟨fun x => ?_, hcq.symm ▸ hzint.sub h1int, ?_⟩
  · rw [hcq, Pi.sub_apply, hzq, h1q, h1, he]
  · simp only [properIntegral, hcq, Pi.sub_apply, integral_sub hzint h1int]
    change D.shiftedIntegral b ω s f.val z t - D.shiftedIntegral b ω s f.val 1 t = _
    rw [D.shiftedIntegral_of_mem b ω s f.val D.K.one_mem]

include h hcut hs in

theorem properSum_continues (f : tests F G) (z : A) :
    D.chamber.Continues d (D.properIntegral b ω s f.val z)
      ((ω z : ℂ)⁻¹ • D.continued b ω d s (conjugation D.reductive θ z f).val -
        D.continued b ω d s f.val) := by
  obtain ⟨c, hc⟩ := h.properSum_integrable hcut (Ω := tsupport f.val) (U := {z})
    f.property.2.1 isCompact_singleton
  have hp := (h.shifted_continues hs f z).add ((h.continues hs f.property).smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg] at hp
  exact hp.congr ⟨c, fun t ht => (hc f (subset_tsupport _) z rfl s hs t ht).2.2.symm⟩

/-- The normalized difference of geometric evaluations as a linear form on tests. -/
def properFunctional (z : A) (t : V D.torus) : tests F G →ₗ[ℂ] ℂ :=
  (ω z : ℂ)⁻¹ • (h.evaluation hs t).comp (conjugation D.reductive θ z) - h.evaluation hs t

theorem properFunctional_apply (z : A) (t : V D.torus) (f : tests F G) :
    h.properFunctional hs z t f = (ω z : ℂ)⁻¹ * h.evaluation hs t (conjugation D.reductive θ z f) -
      h.evaluation hs t f := rfl

include hcut in
/-- The polynomial continuation of the proper sum integral represents this difference. -/
theorem properFunctional_eq_polynomial (z : A) (t : V D.torus) (f : tests F G) :
    h.properFunctional hs z t f = D.chamber.polynomial d (D.properIntegral b ω s f.val z) t := by
  rw [(h.properSum_continues hcut hs f z).polynomial_eq]
  rfl

theorem evaluation_eq_add_proper (f : tests F G) (z : A) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) *
      (h.evaluation hs t f + h.properFunctional hs z t f) := by
  rw [properFunctional_apply, add_sub_cancel, mul_inv_cancel_left₀ (Circle.coe_ne_zero (ω z))]

theorem properFunctional_of_mem {k : A} (hk : k ∈ D.K) (t : V D.torus) :
    h.properFunctional hs k t = 0 := by
  ext f
  rw [properFunctional_apply, h.evaluation_conjugation hs f hk,
    inv_mul_cancel_left₀ (Circle.coe_ne_zero (ω k)), sub_self, LinearMap.zero_apply]

/-- Composition in the translating variable, with the pullback order on tests. -/
theorem properFunctional_mul (z w : A) (t : V D.torus) :
    h.properFunctional hs (z * w) t = h.properFunctional hs z t +
      (ω z : ℂ)⁻¹ • (h.properFunctional hs w t).comp (conjugation D.reductive θ z) := by
  ext f
  have hzw : conjugation D.reductive θ (z * w) f =
      conjugation D.reductive θ w (conjugation D.reductive θ z f) :=
    Subtype.ext (conjugateTest_mul (adelicPointsIso F θ).toMulEquiv z w f.val)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    properFunctional_apply, hzw, map_mul, Circle.coe_mul, mul_inv_rev]
  ring

theorem properFunctional_mul_mem (z : A) {k : A} (hk : k ∈ D.K) (t : V D.torus) :
    h.properFunctional hs (z * k) t = h.properFunctional hs z t := by
  rw [h.properFunctional_mul hs, h.properFunctional_of_mem hs hk]
  simp

end HasExpansion

end Langlands.TraceFormula.Ordinary.Truncation.Data
