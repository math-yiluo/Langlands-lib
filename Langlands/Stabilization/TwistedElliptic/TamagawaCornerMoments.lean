import Langlands.Stabilization.TwistedElliptic.TamagawaCornerMomentsStatement
import Langlands.Stabilization.TwistedElliptic.TamagawaDiffuseMoments
import Langlands.Stabilization.TwistedElliptic.TamagawaMomentProjection
import Langlands.Stabilization.TwistedElliptic.TamagawaMomentRegular

/-! # A Laurent moment sequence from a corner with no bounded character -/

noncomputable section

open MeasureTheory Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open scoped ComplexConjugate

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

private theorem null_of_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : X → ℝ) (ha : ∀ t, μ {x | a x = t} = 0) (c : ℝ) (hc : c ≠ 0)
    (q : X → unitInterval) (hq : ∀ x, (q x : ℝ) = (c * a x) ^ 2) :
    ∀ t, μ (q ⁻¹' {t}) = 0 := by
  intro t
  apply measure_mono_null _ (measure_union_null (ha (Real.sqrt t / c)) (ha (-Real.sqrt t / c)))
  intro x hx
  have he : (c * a x) ^ 2 = Real.sqrt t ^ 2 := by
    rw [← hq, show q x = t from hx, Real.sq_sqrt t.2.1]
  rw [mul_comm] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp (eq_div_iff hc |>.mpr) (eq_div_iff hc |>.mpr)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
private theorem simultaneously_scale {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (χ : X → Corner μ K hK →ₐ[ℂ] ℂ) (hc : ∀ a, Continuous fun x => χ x a)
    (a : Corner μ K hK) :
    ∃ c : ℝ, 0 < c ∧ (∫ g, ‖((c : ℂ) • a) g‖ ∂μ) ≤ 1 ∧
      ∀ x, ‖χ x ((c : ℂ) • a)‖ ≤ 1 := by
  let f : C(X, ℂ) := ⟨_, hc a⟩
  let r := ∫ g, ‖a g‖ ∂μ
  have hr : 0 ≤ r := integral_nonneg fun _ => norm_nonneg _
  let M := 1 + r + ‖f‖
  have hp : 0 < M := by unfold M; positivity
  have hn : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨M⁻¹, inv_pos.mpr hp, ?_, fun x => ?_⟩
  · change (∫ g, ‖((M⁻¹ : ℝ) : ℂ) * a g‖ ∂μ) ≤ 1
    simp only [norm_mul, hn, integral_const_mul]
    change M⁻¹ * r ≤ 1
    rw [inv_mul_le_iff₀ hp, mul_one]
    unfold M
    linarith [norm_nonneg f]
  · rw [map_smul, norm_smul, hn, inv_mul_le_iff₀ hp, mul_one]
    exact (f.norm_coe_le_norm x).trans (by unfold M; linarith)

set_option maxHeartbeats 800000 in
/-- A finite type commutative corner whose characters are unbounded for the
identity square norm contains a contraction with diffuse Laurent moments. -/
theorem exists_corner_moments (h1 : μ (K : Set G) = 1)
    (hcomm : ∀ a b : Corner μ K hK, a * b = b * a) (hft : Algebra.FiniteType ℂ (Corner μ K hK))
    (hu : ∀ (ψ : Corner μ K hK →ₐ[ℂ] ℂ) (C : ℝ),
      ∃ f : Corner μ K hK, C * ((star f * f) 1).re < ‖ψ f‖ ^ 2) :
    ∃ b : Corner μ K hK, (∫ g, ‖b g‖ ∂μ) ≤ 1 ∧
      HasLaurentMoments (fun k => (((star b * b) ^ k) 1).re) := by
  obtain ⟨X, t, d, s, m, l, ν, hp, χ, hc, hstar, hsq⟩ := exists_corner_spectrum μ K hK h1 hcomm
  have hi (f : Corner μ K hK) : Integrable (fun x => ‖χ x f‖ ^ 2) ν :=
    ((hc f).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨a, ha⟩ := exists_null_projection ν χ (fun f => (hc f).measurable) hft hi
    (fun ψ C => by simp only [hsq]; exact hu ψ C)
  obtain ⟨c, hpos, hL, hχ⟩ := simultaneously_scale μ K hK χ hc (a + star a)
  let b := (c : ℂ) • (a + star a)
  let q (x : X) : unitInterval := ⟨‖χ x b‖ ^ 2, sq_nonneg _,
    by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hχ x) 2⟩
  have hq (x : X) : (q x : ℝ) = (2 * c * (χ x a).re) ^ 2 := by
    have he : χ x b = ((2 * c * (χ x a).re : ℝ) : ℂ) := by
      simp only [b, map_smul, smul_eq_mul, map_add, hstar, Complex.add_conj]
      push_cast
      ring
    change ‖χ x b‖ ^ 2 = _
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨b, hL, hasLaurentMoments_of_null_fibers ν q (((hc b).norm.pow 2).measurable.subtype_mk)
    (null_of_sq ν (fun x => (χ x a).re) ha (2 * c) (by positivity) q hq) ?_⟩
  intro k
  have hb : Commute (star b) b := hcomm _ _
  rw [hb.mul_pow, ← star_pow, ← hsq]
  apply integral_congr_ae
  filter_upwards with x
  change ‖χ x (b ^ k)‖ ^ 2 = (‖χ x b‖ ^ 2) ^ k
  rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

universe u

/-- The character criterion, with all the Haar and corner data quantified. -/
theorem cornerLaurentMoments : CornerLaurentMomentsStatement.{u} := by
  intro G _ _ _ _ _ μ _ _ _ K hK
  exact exists_corner_moments μ K hK

end Langlands.Stabilization.TwistedElliptic.TraceDensity
