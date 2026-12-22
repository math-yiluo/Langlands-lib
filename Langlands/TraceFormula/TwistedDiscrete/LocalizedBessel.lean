import Langlands.TraceFormula.TwistedDiscrete.FrameAverage
import Langlands.Analysis.KernelExpansionLemmas

/-! # Localized Bessel bounds for counting automorphic eigenrows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported Pointwise InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Localization

variable {Q : Type*} [MeasurableSpace Q] {ν : Measure Q}

/-- The squared mass of a class on a region of the quotient. -/
def localizedMass (S : Set Q) (v : Lp ℂ 2 ν) : ℝ := ∫ q in S, ‖v q‖ ^ 2 ∂ν

private theorem sq_integrable (v : Lp ℂ 2 ν) : Integrable (fun q => ‖v q‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

theorem localizedMass_univ (v : Lp ℂ 2 ν) : localizedMass Set.univ v = ‖v‖ ^ 2 := by
  rw [localizedMass, Measure.restrict_univ, integral_sq_norm_L2]

theorem localizedMass_le (S : Set Q) (v : Lp ℂ 2 ν) : localizedMass S v ≤ ‖v‖ ^ 2 := by
  rw [← integral_sq_norm_L2]
  exact setIntegral_le_integral (sq_integrable v) (Eventually.of_forall fun _ => sq_nonneg _)

/-- A vector with at least half its squared mass on a region retains at least
one eighth there after a perturbation of norm at most one quarter. -/
theorem localizedMass_perturb {S : Set Q} {u v : Lp ℂ 2 ν} (hu : 1 / 2 ≤ localizedMass S u)
    (hv : ‖v - u‖ ≤ 1 / 4) : 1 / 8 ≤ localizedMass S v := by
  have hm : localizedMass S u ≤ 2 * localizedMass S v + 2 * localizedMass S (v - u) := by
    unfold localizedMass
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((sq_integrable v).integrableOn.const_mul 2)
        ((sq_integrable (v - u)).integrableOn.const_mul 2)]
    apply integral_mono_ae (sq_integrable u).integrableOn (((sq_integrable v).integrableOn.const_mul 2).add
      ((sq_integrable (v - u)).integrableOn.const_mul 2))
    filter_upwards [ae_restrict_of_ae (s := S) (Lp.coeFn_sub v u)] with q hq
    change ‖u q‖ ^ 2 ≤ 2 * ‖v q‖ ^ 2 + 2 * ‖(v - u) q‖ ^ 2
    change (v - u) q = v q - u q at hq
    rw [hq]
    have h₁ := norm_sub_le (v q) (v q - u q)
    rw [sub_sub_cancel] at h₁
    nlinarith [sq_nonneg (‖v q‖ - ‖v q - u q‖),
      pow_le_pow_left₀ (norm_nonneg _) h₁ 2]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  linarith [localizedMass_le S (v - u)]

/-- Count vectors by a pointwise square-sum bound on approximations. The
bound need only hold almost everywhere on the observed set. -/
theorem card_le_of_localizedMass [IsFiniteMeasure ν] {I : Type*} [Fintype I]
    (S : Set Q) (u v : I → Lp ℂ 2 ν) (hu : ∀ i, 1 / 2 ≤ localizedMass S (u i))
    (hv : ∀ i, ‖v i - u i‖ ≤ 1 / 4) (B : ℝ)
    (hb : ∀ᵐ q ∂ν.restrict S, ∑ i, ‖v i q‖ ^ 2 ≤ B) :
    (Fintype.card I : ℝ) ≤ 8 * ν.real S * B := by
  have hsum : ∑ i, localizedMass S (v i) ≤ ν.real S * B := by
    unfold localizedMass
    rw [← integral_finsetSum _ (fun i _ => (sq_integrable (v i)).integrableOn),
      ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae (integrable_finsetSum _ (fun i _ => (sq_integrable (v i)).integrableOn))
      (integrable_const B) hb
  have hl : ∑ _i : I, (1 / 8 : ℝ) ≤ ∑ i, localizedMass S (v i) :=
    Finset.sum_le_sum fun i _ => localizedMass_perturb (hu i) (hv i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  linarith

end Localization

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ₀" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ₀
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Q₀" => CanonicalQuotient F G

/-- Measure in the quotient subgroup of a conjugated set of possible overlaps. -/
def overlapMass (V : Set H) (x : H) : ℝ :=
  (canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hG).real
    (Subtype.val ⁻¹' ((fun a => x * a * x⁻¹) '' (V * V⁻¹)))

/-- A single probability kernel gives a Bessel bound simultaneously for
every finite orthonormal family on the canonical automorphic quotient. -/
theorem canonical_smoothing_bessel (f : C_c(H, ℝ)) (hp : ∀ a, 0 ≤ f a)
    (hm : ∫ a, f a ∂dg = 1) (B : ℝ) (hb : ∀ a, f a ≤ B) (S : Set Q₀) (hS : MeasurableSet S)
    (D : ℝ) (hD : ∀ q ∈ S, ∃ x : H, LeftCosetSpace.mk Γ x = q ∧ overlapMass hG (tsupport f) x ≤ D)
    {I : Type*} [Fintype I] {e : I → E} (he : Orthonormal ℂ e) :
    let hf : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    let T := canonicalL2IntegratedAction hG (fun g => (f g : ℂ)) hf.ofReal
    ∀ᵐ q ∂(μ₀).restrict S, ∑ i, ‖T (e i) q‖ ^ 2 ≤ B * D := by
  intro hf T
  let k : C_c(H, ℂ) := ⟨⟨fun a => (f a : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
    f.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hk (a : H) : ‖k a‖ = f a := by
    change ‖(f a : ℂ)‖ = f a
    rw [Complex.norm_real, Real.norm_of_nonneg (hp a)]
  have hsup : tsupport k = tsupport f := by
    have hsupp : Function.support k = Function.support f := by
      ext a
      change (f a : ℂ) ≠ 0 ↔ f a ≠ 0
      simp
    exact congrArg closure hsupp
  obtain ⟨w, -, hrep, hw⟩ := exists_canonicalConvolutionKernel hG k
  have hb₀ := (hp 1).trans (hb 1)
  have hae : ∀ᵐ q ∂μ₀, ∀ i ∈ (Finset.univ : Finset I),
      T (e i) q = canonicalL2Smoothing k (e i) q.out :=
    (eventually_all_finset _).mpr fun i _ => canonicalL2IntegratedAction_ae_eq hG k hf.ofReal (e i)
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hae] with q hq heq
  obtain ⟨x, rfl, hx⟩ := hD q hq
  have hr (i : I) : ‖T (e i) (LeftCosetSpace.mk Γ x)‖ = ‖⟪e i, w x⟫_ℂ‖ := by
    rw [heq i (Finset.mem_univ i), out_mk_eq (canonicalL2Smoothing_mul k (e i)) x,
      norm_inner_symm]
    exact congrArg norm (hrep x (e i)).2.symm
  simp_rw [hr]
  refine (he.sum_inner_products_le (w x) (s := Finset.univ)).trans ?_
  have h := hw x B (fun a => (hk a).trans_le (hb a))
  simp_rw [hk] at h
  rw [hm, mul_one, hsup] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx hb₀)

variable {hG} {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- Localized counting estimate at one cutoff for the projected directions. -/
theorem AgreesOnNormOne.card_le (ha : AgreesOnNormOne hG ρ) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hU : IsCompact (U : Set Hf)) {R δ : ℝ} (hδ : Real.sqrt R * δ ≤ 1 / 4)
    (f : C_c(H, ℝ)) (hp : ∀ a, 0 ≤ f a) (hm : ∫ a, f a ∂dg = 1)
    (hsupp : Function.support f ⊆ frameBall hs X U δ) (B : ℝ) (hb : ∀ a, f a ≤ B)
    (S : Set Q₀) (hS : MeasurableSet S) (D : ℝ)
    (hD : ∀ q ∈ S, ∃ x : H, LeftCosetSpace.mk Γ x = q ∧ overlapMass hG (tsupport f) x ≤ D)
    {I : Type*} [Fintype I] {e : I → E} (he : Orthonormal ℂ e)
    (hrow : ∀ i, ∃ s : ℂ, ‖s‖ ≤ R ∧ e i ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s)
    (hl : ∀ i, 1 / 2 ≤ localizedMass S (e i)) :
    (Fintype.card I : ℝ) ≤ 8 * (μ₀).real S * (B * D) := by
  let : IsFiniteMeasure μ₀ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  have hf : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let T := canonicalL2IntegratedAction hG (fun g => (f g : ℂ)) hf.ofReal
  refine card_le_of_localizedMass S e (fun i => T (e i)) hl ?_ (B * D)
    (canonical_smoothing_bessel hG f hp hm B hb S hS D hD he)
  intro i
  obtain ⟨s, hsR, hi⟩ := hrow i
  exact (ha.average_le hρ hU (he.norm_eq_one i) hsR hi f hf hp hm hsupp).trans hδ

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
