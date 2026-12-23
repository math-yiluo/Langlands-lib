import Langlands.TraceFormula.GeometricKernel.SplitDisintegration

/-! # Removing the fixed relative directions from the integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise NNReal

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono
local instance : Fintype (Orbit b.perm) := orbitFintype D.reductive D.maximal b
local notation "A" => AdelicGroupPoints F G
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Y" => Relative b.perm
local notation "B" => SplitFiber D b
local notation "dy" => orbitVolume D b
local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "u₀" => fiberIntegrand D b
local notation "w₀" => conjugationWeight D b
local notation "γ₀" => orbitGamma D b

/-- The remaining integrand at the zero orbit coordinate with the integrated cutoff. -/
def reducedDiagonal (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ)
    (s : Set A) (z : A) (r : B J) : ℂ :=
  d₀ J t ω f s 0 r * w₀ J z r.2.2

local notation "v₀" => reducedDiagonal D b

theorem fiberIntegrand_majorant (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
  (hinv : ∀ (y : Y J) (r : B J), d₀ J t ω f s y r = d₀ J t ω f s 0 r)
    {U : Set A} (hU : IsCompact U)
    (hd : Integrable (d₀ J t ω f s 0) (dr J)) :
    ∃ g : Y J × B J → ℝ, Integrable g ((dy J).prod (dr J)) ∧
      ∀ z ∈ U, ∀ q, ‖u₀ J t ω f s z q‖ ≤ g q := by
  obtain ⟨g,hg,h⟩ := D.orbitGamma_majorant b J hU
  have ht : Integrable (fun y => g (y - L₀ J t)) (dy J) := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right (dy J) (-(L₀ J t))).integrable_comp_of_integrable hg
  refine ⟨_, ht.mul_prod hd.norm, ?_⟩
  intro z hz q
  simp only [fiberIntegrand, hinv, norm_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h z hz _ _) (norm_nonneg _)

theorem integrable_fiberIntegrand (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
  (hinv : ∀ (y : Y J) (r : B J), d₀ J t ω f s y r = d₀ J t ω f s 0 r)
    (z : A) (hd : Integrable (d₀ J t ω f s 0) (dr J)) :
    Integrable (u₀ J t ω f s z) ((dy J).prod (dr J)) := by
  obtain ⟨g,hg,h⟩ := D.fiberIntegrand_majorant b J t ω f s hinv
    (isCompact_singleton (x := z)) hd
  refine hg.mono' ?_ (ae_of_all _ (h z rfl))
  have hm : Measurable (fun q : Y J × B J => (q.1 - L₀ J t, q.2.2.2)) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.snd.snd)
  have he : u₀ J t ω f s z = fun q : Y J × B J =>
      d₀ J t ω f s 0 q.2 * γ₀ J z (q.1 - L₀ J t) q.2.2.2 := by
    funext q
    rw [fiberIntegrand, hinv]
  rw [he]
  exact hd.aestronglyMeasurable.comp_snd.mul
    ((D.measurable_orbitGamma b J z).comp hm).aestronglyMeasurable

theorem integral_fiberIntegrand_left (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
  (hinv : ∀ (y : Y J) (r : B J), d₀ J t ω f s y r = d₀ J t ω f s 0 r)
    (z : A) (r : B J) :
    (∫ y, u₀ J t ω f s z (y,r) ∂(dy J)) = v₀ J t ω f s z r := by
  simp only [fiberIntegrand, hinv, reducedDiagonal, integral_const_mul]
  have he := (D.integral_splitGamma b J t z r.1 r.2.2).2
  simp only [D.splitGamma_equiv] at he
  exact congrArg (fun a => d₀ J t ω f s 0 r * a) he

/-- With product integrability one can integrate out the orbit directions
even without an integrability assumption on the diagonal alone. -/
theorem integral_fiberIntegrand (J : Index b.perm) (t : V D.torus) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
  (hinv : ∀ (y : Y J) (r : B J), d₀ J t ω f s y r = d₀ J t ω f s 0 r)
    (z : A)
    (hi : Integrable (u₀ J t ω f s z) ((dy J).prod (dr J))) :
    Integrable (v₀ J t ω f s z) (dr J) ∧
    (∫ q, u₀ J t ω f s z q ∂((dy J).prod (dr J))) = ∫ r, v₀ J t ω f s z r ∂(dr J) := by
  have he := funext (D.integral_fiberIntegrand_left b J t ω f s hinv z)
  exact ⟨he ▸ hi.integral_prod_right, (integral_prod_symm _ hi).trans
    (congrArg (fun a : B J → ℂ => ∫ r, a r ∂(dr J)) he)⟩


local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

set_option maxHeartbeats 1000000 in
/-- Reduction to a single integral on the complementary directions, Levi and compact. -/
theorem relativeIntegral_reduced (hb : b.Transports) (J : Index b.perm) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      Continuous f → HasCompactSupport f →
      (∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) →
      (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) →
      ∀ t : V D.torus, (∀ (y : Y J) (r : B J), d₀ J t ω f s y r = d₀ J t ω f s 0 r) →
      Integrable (d₀ J t ω f s 0) (dr J) → ∀ z : A,
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f s z q.out.val) (μ₀ J) ∧
      Integrable (v₀ J t ω f s z) (dr J) ∧
      D.relativeIntegral b ω s f z J t = (c : ℂ) * ∫ r, v₀ J t ω f s z r ∂(dr J) := by
  obtain ⟨c,hc,h⟩ := D.relativeIntegral_fiber b hb J
  refine ⟨c,hc,?_⟩
  intro ω f s hω hωΓ hωZ hf hcf hr hs t hinv hd z
  have hi := D.integrable_fiberIntegrand b J t ω f s hinv z hd
  have hq := h ω f s hω hωΓ hωZ hf hcf hr hs t z
  obtain ⟨hv,he⟩ := D.integral_fiberIntegrand b J t ω f s hinv z hi
  exact ⟨hq.1.mpr hi, hv, hq.2.trans (congrArg (fun a => (c : ℂ) * a) he)⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
