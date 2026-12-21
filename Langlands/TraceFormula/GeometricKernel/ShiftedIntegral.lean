import Langlands.TraceFormula.GeometricKernel.Conjugation

/-! # Integrating the shifted diagonal and conjugation by the Iwasawa compact -/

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

/-- Shift only the cutoff, evaluated at a quotient representative. -/
def shifted (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) (q : Q) : ℂ :=
  shiftedDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
    t ω f s z (q.out : A)

/-- The integral on the canonical quotient with the shifted cutoff. -/
def shiftedIntegral (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) : ℂ :=
  ∫ q, D.shifted b ω s f z t q ∂μ

theorem shiftedIntegral_of_mem (s : Set A) (f : A → ℂ) {z : A} (hz : z ∈ D.K) :
    D.shiftedIntegral b ω s f z = D.integrated b ω s f := by
  funext t
  simp only [shiftedIntegral, shifted, shiftedDiagonal_of_mem _ _ _ _ _ _ _ _ _ _ hz,
    integrated, quotientDiagonal]

variable {D b ω} {d : ℕ} {s : Set (AdelicGroupPoints F G)}

namespace HasExpansion

variable (h : D.HasExpansion b ω d) (hs : s = Set.univ ∨ ∃ o : Classes θ, s = o.val)

include h in
/-- Uniform descent, integrability and the change of variables formula for a compact
set of conjugators and a fixed compact bound on the support of the test. -/
theorem shifted_integrable {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    ∃ c : ℝ, ∀ f : tests F G, Function.support f.val ⊆ Ω → ∀ z ∈ U,
    ∀ s : Set A, s = Set.univ ∨ (∃ o : Classes θ, s = o.val) →
    ∀ t, D.chamber.Deep c t →
      (∀ x : A, D.shifted b ω s f.val z t (LeftCosetSpace.mk Γ x) =
        shiftedDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
          t ω f.val s z x) ∧
      Integrable (D.shifted b ω s f.val z t) μ ∧
      D.integrated b ω s (conjugation D.reductive θ z f).val t =
        (ω z : ℂ) * D.shiftedIntegral b ω s f.val z t := by
  let φ : A × A → A := fun y => y.1⁻¹ * y.2 * adelicPointsIso F θ y.1
  have hφ : Continuous φ := (continuous_fst.inv.mul continuous_snd).mul
    ((adelicPointsIso F θ).continuous.comp continuous_fst)
  obtain ⟨c, _, hc⟩ := h _ ((hU.prod hΩ).image hφ)
  refine ⟨c, ?_⟩
  intro f hf z hz s hs t ht
  let g := conjugation D.reductive θ z f
  have hg : Function.support g.val ⊆ φ '' (U ×ˢ Ω) := by
    intro x hx
    refine ⟨(z, z * x * (adelicPointsIso F θ z)⁻¹), ⟨hz, hf hx⟩, ?_⟩
    dsimp only [φ]
    group
  obtain ⟨_, _, _, hgood⟩ := (hc g.val g.property hg).1 s hs
  obtain ⟨hdesc, hint, _⟩ := hgood t ht
  let k := quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
    t ω g.val s
  let r := LeftCosetSpace.rightTranslateHomeomorph Γ z
  have hm : MeasurePreserving r μ μ :=
    canonicalMeasure_rightInvariant F G centralSplitTorusCharacter D.reductive z
  have he (x : A) : k (r (LeftCosetSpace.mk Γ x)) = (ω z : ℂ) *
      shiftedDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
        t ω f.val s z x :=
    (hdesc (x * z)).trans (diagonal_conjugate D.reductive D.maximal D.reflections b
      D.iwasawa D.restriction t ω f.val s x z)
  have hq (q : Q) : k (r q) = (ω z : ℂ) * D.shifted b ω s f.val z t q := by
    have hx := he (q.out : A)
    rw [show LeftCosetSpace.mk Γ (q.out : A) = q from _root_.Quotient.out_eq q] at hx
    exact hx
  refine ⟨fun x => mul_left_cancel₀ (Circle.coe_ne_zero (ω z))
    ((hq (LeftCosetSpace.mk Γ x)).symm.trans (he x)), ?_, ?_⟩
  · have heq : D.shifted b ω s f.val z t = fun q => (ω z : ℂ)⁻¹ * k (r q) := by
      funext q
      rw [hq, inv_mul_cancel_left₀ (Circle.coe_ne_zero (ω z))]
    rw [heq]
    exact (hm.integrable_comp_of_integrable (show Integrable k μ from hint)).const_mul _
  · let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
    change (∫ q, k q ∂μ) = _
    rw [← hm.integral_comp r.measurableEmbedding k]
    simp only [hq, integral_const_mul, shiftedIntegral]

include h hs in
theorem shifted_continues (f : tests F G) (z : A) :
    D.chamber.Continues d (D.shiftedIntegral b ω s f.val z)
      ((ω z : ℂ)⁻¹ • D.continued b ω d s (conjugation D.reductive θ z f).val) := by
  obtain ⟨c, hc⟩ := h.shifted_integrable (Ω := tsupport f.val) (U := {z}) f.property.2.1
    isCompact_singleton
  have hcont := h.continues hs (f := (conjugation D.reductive θ z f).val)
    (conjugation D.reductive θ z f).property
  refine (hcont.smul (ω z : ℂ)⁻¹).congr ⟨c, fun t ht => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, (hc f (subset_tsupport _) z rfl s hs t ht).2.2,
    inv_mul_cancel_left₀ (Circle.coe_ne_zero (ω z))]

theorem evaluation_eq_shifted (f : tests F G) (z : A) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) =
      (ω z : ℂ) * D.chamber.polynomial d (D.shiftedIntegral b ω s f.val z) t := by
  rw [evaluation_apply, (h.shifted_continues hs f z).polynomial_eq, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (Circle.coe_ne_zero (ω z))]

theorem evaluation_conjugation (f : tests F G) {z : A} (hz : z ∈ D.K) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) * h.evaluation hs t f := by
  rw [h.evaluation_eq_shifted hs f z t, D.shiftedIntegral_of_mem b ω s f.val hz]
  rfl

/-- A finite decomposition valid deep in the chamber gives the translated functional
at every parameter, provided each summand has the indicated polynomial continuation. -/
theorem evaluation_conjugation_sum {Idx : Type*} (S : Finset Idx) (f : tests F G) (z : A)
    {J P : Idx → V D.torus → ℂ}
    (hP : ∀ i ∈ S, D.chamber.Continues d (J i) (P i))
    (hJ : ∃ c : ℝ, ∀ t, D.chamber.Deep c t →
      D.shiftedIntegral b ω s f.val z t = ∑ i ∈ S, J i t) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) * ∑ i ∈ S, P i t := by
  have hQ := TraceFormula.Truncation.Chamber.Continues.sum S hP
  obtain ⟨c, hc⟩ := hJ
  have hcont : D.chamber.Continues d (D.shiftedIntegral b ω s f.val z) (∑ i ∈ S, P i) :=
    hQ.congr ⟨c, fun x hx => by rw [Finset.sum_apply, hc x hx]⟩
  rw [h.evaluation_eq_shifted hs f z t, hcont.polynomial_eq, Finset.sum_apply]

end HasExpansion

end Langlands.TraceFormula.Ordinary.Truncation.Data
