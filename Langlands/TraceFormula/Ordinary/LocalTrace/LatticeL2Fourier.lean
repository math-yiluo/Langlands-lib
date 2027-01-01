import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorusOrbits

/-! # Fourier pairing for integrable, square-integrable functions on a lattice times a compact group -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis.CompactCharacterCompleteness
open scoped ComplexConjugate InnerProductSpace Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {Q : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
  (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

namespace CompactTorus

/-- Character coefficient with the same convention as `trace`, for a function on the group. -/
def coefficient (f : Q → ℂ) (χ : PontryaginDual Q) : ℂ :=
  ∫ x, f x * (χ x : ℂ) ∂μ

omit [T2Space Q] [IsTopologicalGroup Q] [μ.IsMulLeftInvariant] [μ.WeaklyRegular] in
theorem inner_vector_toLp (χ : PontryaginDual Q) {f : Q → ℂ} (hf : MemLp f 2 μ) :
    ⟪vector μ χ, hf.toLp f⟫_ℂ = coefficient μ f χ := by
  rw [L2.inner_def, coefficient, vector]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (complexMap χ⁻¹).coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with x hx hx'
  rw [RCLike.inner_apply, hx, hx']
  simp

/-- Compact Parseval for representatives of arbitrary square-integrable classes. -/
theorem hasSum_coefficient {f g : Q → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun χ => coefficient μ f χ * conj (coefficient μ g χ))
      (∫ x, f x * conj (g x) ∂μ) := by
  have h := (HilbertBasis.mk (orthonormal μ) (dense_span μ)).hasSum_inner_mul_inner
    (hg.toLp g) (hf.toLp f)
  have he : ⟪hg.toLp g, hf.toLp f⟫_ℂ = ∫ x, f x * conj (g x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply, hx, hy]
  rw [he] at h
  refine h.congr_fun fun χ => ?_
  rw [HilbertBasis.coe_mk, ← inner_conj_symm, inner_vector_toLp, inner_vector_toLp, mul_comm]

end CompactTorus

namespace LatticeL2

open CompactTorus LatticeFourier

variable {J : Type*} {f g : (J → ℤ) → Q → ℂ}

omit [T2Space Q] [CompactSpace Q] [IsTopologicalGroup Q] [BorelSpace Q]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular] in
theorem summable_coefficient (hf : Summable fun n => ∫ x, ‖f n x‖ ∂μ) (χ : PontryaginDual Q) :
    Summable fun n => ‖coefficient μ (f n) χ‖ := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  unfold coefficient
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Circle.norm_coe, mul_one, le_refl]

theorem summable_sq_coefficient (hf : ∀ n, MemLp (f n) 2 μ)
    (hf₂ : Summable fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) :
    Summable fun p : (J → ℤ) × PontryaginDual Q => ‖coefficient μ (f p.1) p.2‖ ^ 2 := by
  have h (n : J → ℤ) : HasSum (fun χ => ‖coefficient μ (f n) χ‖ ^ 2)
      (∫ x, ‖f n x‖ ^ 2 ∂μ) := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      integral_complex_ofReal] using Complex.hasSum_re (hasSum_coefficient μ (hf n) (hf n))
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun n => (h n).summable, ?_⟩
  exact hf₂.congr fun n => (h n).tsum_eq.symm

theorem summable_coefficient_pair (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₂ : Summable fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) (hg₂ : Summable fun n => ∫ x, ‖g n x‖ ^ 2 ∂μ) :
    Summable fun p : (J → ℤ) × PontryaginDual Q =>
      coefficient μ (f p.1) p.2 * conj (coefficient μ (g p.1) p.2) := by
  refine .of_norm_bounded ((summable_sq_coefficient μ hf hf₂).add
    (summable_sq_coefficient μ hg hg₂)) (fun p => ?_)
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖coefficient μ (f p.1) p.2‖ - ‖coefficient μ (g p.1) p.2‖)]

variable [Fintype J]

/-- Fourier series along the lattice of the compact character coefficients. -/
def transform (f : (J → ℤ) → Q → ℂ) (χ : PontryaginDual Q) : (J → Circle) → ℂ :=
  series fun n => coefficient μ (f n) χ

/-- Pair of transforms on a single unitary twist orbit. -/
def density (f g : (J → ℤ) → Q → ℂ) (χ : PontryaginDual Q) (z : J → Circle) : ℂ :=
  transform μ f χ z * conj (transform μ g χ z)

variable (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
  (hf₁ : Summable fun n => ∫ x, ‖f n x‖ ∂μ) (hg₁ : Summable fun n => ∫ x, ‖g n x‖ ∂μ)
  (hf₂ : Summable fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) (hg₂ : Summable fun n => ∫ x, ‖g n x‖ ^ 2 ∂μ)
  (ν : Measure (J → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hf hg hf₁ hg₁ hf₂ hg₂

theorem summable_integral_norm_density : Summable fun χ => ∫ z, ‖density μ f g χ z‖ ∂ν := by
  refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun χ => ?_)
    ((summable_sq_coefficient μ hf hf₂).prod_symm.prod.add
      (summable_sq_coefficient μ hg hg₂).prod_symm.prod)
  exact integral_norm_pair_le ν (summable_coefficient μ hf₁ χ) (summable_coefficient μ hg₁ χ)

theorem hasSum_integral_density :
    HasSum (fun χ => ∫ z, density μ f g χ z ∂ν) (∑' n, ∫ x, f n x * conj (g n x) ∂μ) := by
  have h : Summable (Function.uncurry (fun n χ =>
      coefficient μ (f n) χ * conj (coefficient μ (g n) χ))) :=
    summable_coefficient_pair μ hf hg hf₂ hg₂
  have hI (χ : PontryaginDual Q) : ∫ z, density μ f g χ z ∂ν =
      ∑' n, coefficient μ (f n) χ * conj (coefficient μ (g n) χ) :=
    integral_pair ν (summable_coefficient μ hf₁ χ) (summable_coefficient μ hg₁ χ)
  simp_rw [hI]
  refine h.prod_symm.prod.hasSum_iff.mpr ?_
  change (∑' χ, ∑' n, coefficient μ (f n) χ * conj (coefficient μ (g n) χ)) = _
  rw [h.tsum_comm]
  exact tsum_congr fun n => (hasSum_coefficient μ (hf n) (hg n)).tsum_eq

/-- The full integral with counting mass on compact characters and Haar probability
on each unitary twist orbit. -/
theorem integral_density [MeasurableSpace (PontryaginDual Q × (J → Circle))]
    [BorelSpace (PontryaginDual Q × (J → Circle))] :
    Integrable (Function.uncurry (density μ f g)) (LatticeTorus.orbitMeasure (PontryaginDual Q) ν) ∧
    (∫ p, density μ f g p.1 p.2 ∂LatticeTorus.orbitMeasure (PontryaginDual Q) ν) =
      ∑' n, ∫ x, f n x * conj (g n x) ∂μ := by
  have hc : Continuous (Function.uncurry (density μ f g)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro χ
    exact (continuous_series (summable_coefficient μ hf₁ χ)).mul
      (Complex.continuous_conj.comp (continuous_series (summable_coefficient μ hg₁ χ)))
  have hi (χ : PontryaginDual Q) : Integrable (density μ f g χ) ν :=
    integrable_pair ν (summable_coefficient μ hf₁ χ) (summable_coefficient μ hg₁ χ)
  have h := LatticeTorus.integrate_orbits ν (Function.uncurry (density μ f g)) hc hi
    (summable_integral_norm_density μ hf hg hf₁ hg₁ hf₂ hg₂ ν)
  exact ⟨h.1, h.2.unique (hasSum_integral_density μ hf hg hf₁ hg₁ hf₂ hg₂ ν)⟩

end LatticeL2
end Langlands.TraceFormula.Ordinary.LocalTrace
