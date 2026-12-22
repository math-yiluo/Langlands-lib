import Langlands.TraceFormula.GeometricKernel.ProperIntegral
import Langlands.TraceFormula.GeometricKernel.RelativeIntegral

/-! # Unfolding the proper correction to the geometric evaluation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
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

local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (roots b.perm J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (roots b.perm J) Measure.haar
local notation "v₀" => intermediateDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

/-- Integral attached to one intermediate index on its own parabolic quotient. -/
def relativeIntegral (s : Set A) (f : A → ℂ) (z : A) (J : Index b.perm) (t : V D.torus) : ℂ :=
  ∫ q, f₀ J t ω f s z q.out.val ∂(μ₀ J)

/-- Sum of the proper relative integrals, as a function of the truncation parameter. -/
def unfoldedProper (s : Set A) (f : A → ℂ) (z : A) : V D.torus → ℂ :=
  let := indices D.reductive D.maximal b.perm
  ∑ J ∈ Finset.univ.erase Set.univ, D.relativeIntegral b ω s f z J

variable {D b ω} {d : ℕ} {s : Set (AdelicGroupPoints F G)}
local notation "Q₁" => NormOneRationalQuotient F G
local notation "μ₁" => normOneRationalQuotientHaarMeasure F G

/-- At a parameter where the combined proper diagonal descends and each intermediate
term unfolds, integrate the finite sum using the norm-one representatives. -/
theorem properIntegral_eq_unfoldedProper {f : A → ℂ} {z : A} {t : V D.torus}
    (hdesc : ∀ x : A, D.properSum b ω s f z t (LeftCosetSpace.mk Γ x) =
      properDiagonal D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
        t ω f s z x)
    (hu : ∀ J : Index b.perm, J ≠ Set.univ →
      Integrable (fun q : Q₁ => v₀ J t ω f s z q.out.val) μ₁ ∧
      (∫ q, v₀ J t ω f s z q.out.val ∂μ₁) = D.relativeIntegral b ω s f z J t) :
    D.properIntegral b ω s f z t = D.unfoldedProper b ω s f z t := by
  let := indices D.reductive D.maximal b.perm
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e μ₁ μ :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  have heq (q : Q₁) : e q = LeftCosetSpace.mk Γ q.out.val := by
    change canonicalNormOneQuotientHomeomorph F G D.reductive q = _
    rw [coe_canonicalNormOneQuotientHomeomorph]
    exact (congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G)) (Quotient.out_eq q)).symm
  unfold properIntegral unfoldedProper
  rw [← he.integral_comp', Finset.sum_apply]
  simp only [heq, hdesc, properDiagonal]
  rw [integral_finsetSum _ (fun J hJ => (hu J (Finset.mem_erase.mp hJ).1).1)]
  exact Finset.sum_congr rfl fun J hJ => (hu J (Finset.mem_erase.mp hJ).1).2

namespace HasExpansion

variable (h : D.HasExpansion b ω d) (hcut : CutoffBoundsStatement)
  (hb : b.Transports) (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)
  (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (roots b.perm I),
    ∀ r : lattice D.i D.ν (roots b.perm I), p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
  (htw : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ p ∈ AdelicGroupPoints.rationalSubgroup F G,
    a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)

include h hcut hb hω hωΓ hωZ hs hr htw in
/-- The finite sum of relative integrals has the same continuation as the proper
correction whenever the individual relative kernels are integrable deep in the chamber. -/
theorem unfoldedProper_continues (f : tests F G) (z : A)
    (hint : ∃ c, ∀ t, D.chamber.Deep c t → ∀ J : Index b.perm, J ≠ Set.univ →
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f.val s z q.out.val) (μ₀ J)) :
    D.chamber.Continues d (D.unfoldedProper b ω s f.val z)
      ((ω z : ℂ)⁻¹ • D.continued b ω d s (conjugation D.reductive θ z f).val -
        D.continued b ω d s f.val) := by
  obtain ⟨c, hc⟩ := h.properSum_integrable hcut (Ω := tsupport f.val) (U := {z})
    f.property.2.1 isCompact_singleton
  obtain ⟨a, ha⟩ := hint
  apply (h.properSum_continues hcut hs f z).congr
  refine ⟨max c a, fun t ht => properIntegral_eq_unfoldedProper
    (hc f (subset_tsupport _) z rfl s hs t (ht.mono (le_max_left _ _))).1 ?_⟩
  intro J hJ
  exact integral_intermediateDiagonal D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hcut hb hω hωΓ hωZ f.property.1.1 f.property.2.1 hr htw J t z
    (ha t (ht.mono (le_max_right _ _)) J hJ)

include h hcut hb hω hωΓ hωZ hs hr htw in
/-- The conjugation formula at every parameter, given polynomial continuations
of the proper relative integrals with a common degree bound. -/
theorem evaluation_conjugation_unfolded (f : tests F G) (z : A)
    (hint : ∃ c, ∀ t, D.chamber.Deep c t → ∀ J : Index b.perm, J ≠ Set.univ →
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f.val s z q.out.val) (μ₀ J))
    (p : Index b.perm → V D.torus → ℂ)
    (hp : ∀ J, J ≠ Set.univ → D.chamber.Continues d (D.relativeIntegral b ω s f.val z J) (p J))
    (t : V D.torus) :
    let := indices D.reductive D.maximal b.perm
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) *
      (h.evaluation hs t f + ∑ J ∈ Finset.univ.erase Set.univ, p J t) := by
  let := indices D.reductive D.maximal b.perm
  have he := h.unfoldedProper_continues hcut hb hω hωΓ hωZ hs hr htw f z hint
  have hp' : D.chamber.Continues d (D.unfoldedProper b ω s f.val z)
      (∑ J ∈ Finset.univ.erase Set.univ, p J) := by
    unfold unfoldedProper
    exact TraceFormula.Truncation.Chamber.Continues.sum _ (fun J hJ =>
      hp J (Finset.mem_erase.mp hJ).1)
  have hsum := congrFun (he.unique hp') t
  rw [Finset.sum_apply] at hsum
  rw [h.evaluation_eq_add_proper hs f z t]
  exact congrArg (fun a => (ω z : ℂ) * (h.evaluation hs t f + a)) hsum

end HasExpansion
end Langlands.TraceFormula.Ordinary.Truncation.Data
