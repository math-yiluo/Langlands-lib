import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeFourier
import Langlands.TraceFormula.Ordinary.LocalTrace.CompactCentralTrace
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The central trace on a product of a lattice and a group compact modulo the centre data -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorus

open CompactTorus LatticeFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A continuous central test on each lattice slice with summable uniform bounds. -/
structure Test (J : Type*) (Z : Subgroup G) (ζ : Z →* Circle) where
  slice : (J → ℤ) → CompactTorus.Test Z ζ
  bound : ∃ C : (J → ℤ) → ℝ, Summable C ∧ ∀ n x, ‖(slice n).val x‖ ≤ C n

variable {J : Type*} {Z : Subgroup G} {ζ : Z →* Circle} (f g : Test J Z ζ)
  [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- The geometric sum over all lattice slices. -/
def geometric : ℂ := ∑' n, ∫ q, orbital (f.slice n) (g.slice n) q ∂μ

variable [Fintype J]

/-- The value of the twisted character on the test. -/
def transform (τ : Param Z ζ) : (J → Circle) → ℂ :=
  series (fun n => character (f.slice n) μ τ)

/-- The spectral integrand at a character and its contragredient. -/
def density (τ : Param Z ζ) (z : J → Circle) : ℂ :=
  transform f μ τ z * conj (transform g μ τ z)

variable [IsProbabilityMeasure μ]

omit [Fintype J] in
theorem summable_character (τ : Param Z ζ) :
    Summable fun n => ‖character (f.slice n) μ τ‖ := by
  obtain ⟨C, hC, h⟩ := f.bound
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hC
  unfold character
  have hb : ∀ᵐ q ∂μ, ‖untwist (f.slice n) τ q‖ ≤ C n := by
    filter_upwards with q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simpa only [untwist_mk, norm_mul, Circle.norm_coe, mul_one] using
      (show ‖(f.slice n).val x‖ ≤ C n from h n x)
  simpa using norm_integral_le_of_norm_le_const hb

theorem continuous_transform (τ : Param Z ζ) : Continuous (transform f μ τ) :=
  continuous_series (summable_character f μ τ)

private lemma summable_bound_mul {N : Type*} {C D : N → ℝ}
    (hC : Summable C) (hD : Summable D) (hc : ∀ n, 0 ≤ C n) (hd : ∀ n, 0 ≤ D n) :
    Summable fun n => C n * D n := by
  have hi : Function.Injective (fun n : N => (n, n)) := fun _ _ h => (Prod.mk.inj h).1
  exact (hC.mul_of_nonneg hD hc hd).comp_injective hi

omit [Fintype J] in
theorem summable_norm_orbital :
    Summable fun n => ∫ q, ‖orbital (f.slice n) (g.slice n) q‖ ∂μ := by
  obtain ⟨C, hC, hc⟩ := f.bound
  obtain ⟨D, hD, hd⟩ := g.bound
  have hC0 n := (norm_nonneg _).trans (hc n 1)
  have hD0 n := (norm_nonneg _).trans (hd n 1)
  refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) (summable_bound_mul hC hD hC0 hD0)
  have hb : ∀ᵐ q ∂μ, ‖‖orbital (f.slice n) (g.slice n) q‖‖ ≤ C n * D n := by
    filter_upwards with q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [norm_norm, orbital_mk, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hc n x) (hd n x) (norm_nonneg _) (hC0 n)
  exact (le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const hb)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace (G ⧸ Z)]
  [BorelSpace (G ⧸ Z)] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

omit [Fintype J] in
theorem summable_sq_character (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    Summable fun p : (J → ℤ) × Param Z ζ => ‖character (f.slice p.1) μ p.2‖ ^ 2 := by
  have h (n : J → ℤ) : HasSum (fun τ => ‖character (f.slice n) μ τ‖ ^ 2)
      (∫ q, orbital (f.slice n) (f.slice n) q ∂μ).re := by
    simpa only [spectral, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
      Complex.hasSum_re (hasSum_spectral (f.slice n) (f.slice n) μ hZ hζ)
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun n => (h n).summable, ?_⟩
  refine .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (summable_norm_orbital f f μ)
  rw [(h n).tsum_eq]
  exact (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)

omit [Fintype J] in
theorem summable_coeff_pair (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    Summable fun p : (J → ℤ) × Param Z ζ =>
      spectral (f.slice p.1) (g.slice p.1) μ p.2 := by
  refine .of_norm_bounded ((summable_sq_character f μ hZ hζ).add
    (summable_sq_character g μ hZ hζ)) (fun p => ?_)
  simp only [spectral, norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖character (f.slice p.1) μ p.2‖ - ‖character (g.slice p.1) μ p.2‖)]

variable (ν : Measure (J → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem summable_integral_norm_density (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    Summable fun τ => ∫ z, ‖density f g μ τ z‖ ∂ν := by
  refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun τ => ?_)
    ((summable_sq_character f μ hZ hζ).prod_symm.prod.add
      (summable_sq_character g μ hZ hζ).prod_symm.prod)
  exact integral_norm_pair_le ν (summable_character f μ τ) (summable_character g μ τ)

/-- The diagonal pairing, with Haar integration along every unitary twist orbit. -/
theorem hasSum_integral_density (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    HasSum (fun τ => ∫ z, density f g μ τ z ∂ν) (geometric f g μ) := by
  have h : Summable (Function.uncurry
      (fun n τ => spectral (f.slice n) (g.slice n) μ τ)) := summable_coeff_pair f g μ hZ hζ
  have hI (τ : Param Z ζ) : ∫ z, density f g μ τ z ∂ν =
      ∑' n, spectral (f.slice n) (g.slice n) μ τ :=
    integral_pair ν (summable_character f μ τ) (summable_character g μ τ)
  simp_rw [hI]
  refine h.prod_symm.prod.hasSum_iff.mpr ?_
  change (∑' τ, ∑' n, spectral (f.slice n) (g.slice n) μ τ) = _
  rw [h.tsum_comm]
  exact tsum_congr fun n => (hasSum_spectral (f.slice n) (g.slice n) μ hZ hζ).tsum_eq

end Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorus
