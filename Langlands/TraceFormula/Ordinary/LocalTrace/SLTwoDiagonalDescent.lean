import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalDistribution

/-! Descent to the character image on the diagonal torus. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {Z : Subgroup (normOne F)}
  (ζ : π.central Z →* Circle)
  [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ]

local notation "M" => (diagonal F ⧸ π.central Z)
local notation "η" => (ζ.comp (π.includeCentral Z))

/-- The simultaneous character transform with fixed central restriction. -/
def transform : π.Schwartz ζ →ₗ[ℂ] (π.Fibre Z η → ℂ) where
  toFun f := π.character f μ
  map_add' f g := by
    funext χ
    change (∫ x, π.untwist (f + g) χ x ∂π.diagonalMeasure Z μ) =
      (∫ x, π.untwist f χ x ∂π.diagonalMeasure Z μ) + (∫ x, π.untwist g χ x ∂π.diagonalMeasure Z μ)
    rw [← integral_add (π.untwist_integral f μ χ).1 (π.untwist_integral g μ χ).1]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [π.untwist_mk, CentralSchwartz.coe_add, Pi.add_apply, add_mul]
  map_smul' c f := by
    funext χ
    change (∫ x, π.untwist (c • f) χ x ∂π.diagonalMeasure Z μ) =
      c * (∫ x, π.untwist f χ x ∂π.diagonalMeasure Z μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [π.untwist_mk, CentralSchwartz.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable {ζ} [μ.IsMulLeftInvariant]

omit [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
    [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)] in
theorem orbital_self_re (f : π.Schwartz ζ) (x : M) :
    (π.orbital f f x).re = ‖f x.out‖ ^ 2 := by
  change (f x.out * conj (f x.out)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem eq_zero_of_integral_self (f : π.Schwartz ζ)
    (h : (∫ x, π.orbital f f x ∂π.diagonalMeasure Z μ) = 0) : f = 0 := by
  have hi := (π.orbital_integral f f μ).1
  have he : (∫ x, (π.orbital f f x).re ∂π.diagonalMeasure Z μ) = 0 := by
    exact (integral_re hi).trans (congrArg Complex.re h)
  have hnn : 0 ≤ fun x => (π.orbital f f x).re := fun x => by
    change 0 ≤ (π.orbital f f x).re
    rw [π.orbital_self_re]
    positivity
  have hae := (integral_eq_zero_iff_of_nonneg hnn hi.re).mp he
  have hc : Continuous (fun x => (π.orbital f f x).re) :=
    Complex.continuous_re.comp (π.orbital f f).continuous
  have hz := (hc.ae_eq_iff_eq (π.diagonalMeasure Z μ) continuous_zero).mp hae
  apply CentralSchwartz.ext
  intro x
  have hx := congrFun hz (QuotientGroup.mk x)
  simp only [π.orbital_mk, Complex.mul_conj, Complex.ofReal_re, Pi.zero_apply,
    Complex.normSq_eq_zero] at hx
  exact hx

variable [μ.WeaklyRegular] (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ)

include ν hZ hζ in
theorem transform_injective : Function.Injective (π.transform ζ μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply π.eq_zero_of_integral_self μ f
  have h := π.hasSum_spectral f f μ ν hZ hζ
  change π.character f μ = 0 at hf
  simp only [spectral, hf, Pi.zero_apply, zero_mul, integral_zero] at h
  exact h.unique hasSum_zero

/-- The invariant test space realized by actual character values. -/
abbrev Image (ζ : π.central Z →* Circle) := LinearMap.range (π.transform ζ μ)

/-- On a torus the map to the character image has trivial kernel. -/
def toImage : π.Schwartz ζ ≃ₗ[ℂ] π.Image μ ζ :=
  LinearEquiv.ofInjective (π.transform ζ μ) (π.transform_injective μ ν hZ hζ)

variable [MeasurableSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]

/-- Spectral pairing defined using only the two functions on the character fibre. -/
def invariantPairing (a b : π.Image μ ζ) : ℂ :=
  ∫ p, a.val (π.characters Z η p) * conj (b.val (π.characters Z η p))
    ∂LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν

include hZ hζ in
theorem integrable_image_pair (a b : π.Image μ ζ) :
    Integrable (fun p => a.val (π.characters Z η p) * conj (b.val (π.characters Z η p)))
      (LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν) := by
  let _ : MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F))) := ⊤
  obtain ⟨f, rfl⟩ := (π.toImage μ ν hZ hζ).surjective a
  obtain ⟨g, rfl⟩ := (π.toImage μ ν hZ hζ).surjective b
  exact (π.distribution_spectral f g μ ν hZ hζ).1

theorem invariantPairing_apply [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
    (f g : π.Schwartz ζ) :
    π.invariantPairing μ ν (π.toImage μ ν hZ hζ f) (π.toImage μ ν hZ hζ g) =
      π.distribution f g μ := (π.distribution_spectral f g μ ν hZ hζ).2.symm

theorem invariantPairing_geometric (a b : π.Image μ ζ) :
    π.invariantPairing μ ν a b = ∫ p, π.orbital ((π.toImage μ ν hZ hζ).symm a)
      ((π.toImage μ ν hZ hζ).symm b) p ∂π.diagonalMeasure Z μ := by
  let _ : MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F))) := ⊤
  obtain ⟨f, rfl⟩ := (π.toImage μ ν hZ hζ).surjective a
  obtain ⟨g, rfl⟩ := (π.toImage μ ν hZ hζ).surjective b
  rw [π.invariantPairing_apply, π.distribution_eq, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
