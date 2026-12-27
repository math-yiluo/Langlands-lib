import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalMeasure

/-! Central Schwartz trace identity on the split diagonal Levi. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {Z : Subgroup (normOne F)}
  {ζ : π.central Z →* Circle} (f g : π.Schwartz ζ)

local notation "M" => (diagonal F ⧸ π.central Z)
local notation "Q" => (normOne F ⧸ Z)
local notation "η" => (ζ.comp (π.includeCentral Z))
local notation "N" => (Unit → ℤ)

private theorem schwartz_continuous : Continuous (f : diagonal F → ℂ) := by
  obtain ⟨K, hK, _⟩ := π.schwartz_level f
  exact (hK.isLocallyConstant (K := K)).continuous

omit [LocallyCompactSpace F] in
private theorem continuous_quotient {φ : diagonal F → ℂ} (hc : Continuous φ)
    (he : IsEquivariant (π.central Z) 1 φ) : Continuous (onQuotient φ : M → ℂ) := by
  rw [(QuotientGroup.isQuotientMap_mk (π.central Z)).continuous_iff]
  simpa only [Function.comp_def, onQuotient_mk he] using hc

/-- Orbital integrand on the diagonal quotient. -/
def orbital : C(M, ℂ) :=
  ⟨onQuotient (fun x => f x * conj (g x)),
    π.continuous_quotient ((π.schwartz_continuous f).mul
      (Complex.continuous_conj.comp (π.schwartz_continuous g)))
      (f.isEquivariant.mul_conj g.isEquivariant)⟩

theorem orbital_mk (x : diagonal F) :
    π.orbital f g (QuotientGroup.mk x) = f x * conj (g x) :=
  onQuotient_mk (f.isEquivariant.mul_conj g.isEquivariant) x

theorem orbital_point (n : N) (q : Q) :
    π.orbital f g (π.classPoint Z n q) =
      CompactTorus.orbital ((π.slices f).slice n) ((π.slices g).slice n) q := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [π.classPoint_mk, π.orbital_mk, CompactTorus.orbital_mk]
  rfl

omit [LocallyCompactSpace F] in
theorem fibre_restrict (χ : π.Fibre Z η) (c : π.central Z) : χ.val c.val = ζ c := by
  obtain ⟨u, hu, e⟩ := c.property
  have h : π.includeCentral Z ⟨u, hu⟩ = c := Subtype.ext e
  rw [← h]
  exact χ.property ⟨u, hu⟩

omit [LocallyCompactSpace F] in
theorem equivariant_untwist (χ : π.Fibre Z η) :
    IsEquivariant (π.central Z) 1 (fun x => f x * (χ.val x : ℂ)) := by
  intro c x
  simp only [f.isEquivariant c x, map_mul, π.fibre_restrict χ, Circle.coe_mul,
    MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul,
    mul_mul_mul_comm (ζ c : ℂ)⁻¹ (f x), inv_mul_cancel₀ (Circle.coe_ne_zero _)]

/-- Integrand of the character on a Schwartz test, descended to the central quotient. -/
def untwist (χ : π.Fibre Z η) : C(M, ℂ) :=
  ⟨onQuotient (fun x => f x * (χ.val x : ℂ)),
    π.continuous_quotient ((π.schwartz_continuous f).mul
      (continuous_subtype_val.comp χ.val.continuous)) (π.equivariant_untwist f χ)⟩

theorem untwist_mk (χ : π.Fibre Z η) (x : diagonal F) :
    π.untwist f χ (QuotientGroup.mk x) = f x * (χ.val x : ℂ) :=
  onQuotient_mk (π.equivariant_untwist f χ) x

theorem untwist_point (τ : CompactTorus.Param Z η) (z : Unit → Circle) (n : N) (q : Q) :
    π.untwist f (π.characters Z η (τ, z)) (π.classPoint Z n q) =
      CompactTorus.untwist ((π.slices f).slice n) τ q * conj (torusCharacter n z) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [π.classPoint_mk, π.untwist_mk, CompactTorus.untwist_mk]
  change f (π.point (n ()) u) * (π.twist τ.val z (π.point (n ()) u) : ℂ) = _
  rw [π.twist_fourier, ← mul_assoc]
  rfl

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ]

theorem orbital_integral :
    Integrable (π.orbital f g) (π.diagonalMeasure Z μ) ∧
    (∫ x, π.orbital f g x ∂π.diagonalMeasure Z μ) =
      LatticeTorus.geometric (π.slices f) (π.slices g) μ := by
  have h := π.integrate_slices Z μ _ (π.orbital f g).continuous
    (fun n => ((π.orbital f g).continuous.comp (π.continuous_classPoint Z n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (by
      simp only [π.orbital_point]
      exact LatticeTorus.summable_norm_orbital _ _ μ)
  refine ⟨h.1, ?_⟩
  simpa only [π.orbital_point, LatticeTorus.geometric] using h.2.tsum_eq.symm

theorem untwist_integral (χ : π.Fibre Z η) :
    Integrable (π.untwist f χ) (π.diagonalMeasure Z μ) ∧
    HasSum (fun n => ∫ q, π.untwist f χ (π.classPoint Z n q) ∂μ)
      (∫ x, π.untwist f χ x ∂π.diagonalMeasure Z μ) := by
  apply π.integrate_slices Z μ _ (π.untwist f χ).continuous
  · intro n
    exact ((π.untwist f χ).continuous.comp (π.continuous_classPoint Z n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨C, hC, h⟩ := (π.slices f).bound
  refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hC
  have hb : ∀ᵐ q ∂μ, ‖‖π.untwist f χ (π.classPoint Z n q)‖‖ ≤ C n := by
    filter_upwards with q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [norm_norm, π.classPoint_mk, π.untwist_mk, norm_mul, Circle.norm_coe, mul_one]
    exact h n u
  exact (le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const hb)

/-- Evaluation of the one-dimensional representation with the prescribed central character. -/
def character (χ : π.Fibre Z η) : ℂ := ∫ x, π.untwist f χ x ∂π.diagonalMeasure Z μ

theorem character_eq (τ : CompactTorus.Param Z η) (z : Unit → Circle) :
    π.character f μ (π.characters Z η (τ, z)) = LatticeTorus.transform (π.slices f) μ τ z := by
  unfold character LatticeTorus.transform LatticeFourier.series
  rw [← (π.untwist_integral f μ _).2.tsum_eq]
  apply tsum_congr
  intro n
  simp only [π.untwist_point, integral_mul_const, CompactTorus.character]

/-- The same unitary character is paired with its contragredient on the second test. -/
def spectral (τ : CompactTorus.Param Z η) (z : Unit → Circle) : ℂ :=
  π.character f μ (π.characters Z η (τ, z)) * conj (π.character g μ (π.characters Z η (τ, z)))

theorem spectral_eq (τ : CompactTorus.Param Z η) :
    π.spectral f g μ τ = LatticeTorus.density (π.slices f) (π.slices g) μ τ := by
  funext z
  rw [spectral, π.character_eq, π.character_eq]
  rfl

variable (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν]

theorem integrable_spectral (τ : CompactTorus.Param Z η) :
    Integrable (π.spectral f g μ τ) ν := by
  rw [π.spectral_eq]
  exact LatticeFourier.integrable_pair ν (LatticeTorus.summable_character (π.slices f) μ τ)
    (LatticeTorus.summable_character (π.slices g) μ τ)

variable [μ.IsMulLeftInvariant] [μ.WeaklyRegular] [ν.IsMulLeftInvariant]

theorem summable_integral_norm_spectral (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ) :
    Summable fun τ => ∫ z, ‖π.spectral f g μ τ z‖ ∂ν := by
  simp only [π.spectral_eq]
  exact LatticeTorus.summable_integral_norm_density _ _ μ ν hZ
    (hζ.comp (π.continuous_includeCentral Z))

theorem hasSum_spectral (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ) :
    HasSum (fun τ => ∫ z, π.spectral f g μ τ z ∂ν)
      (∫ x, π.orbital f g x ∂π.diagonalMeasure Z μ) := by
  simp only [π.spectral_eq, (π.orbital_integral f g μ).2]
  exact LatticeTorus.hasSum_integral_density _ _ μ ν hZ
    (hζ.comp (π.continuous_includeCentral Z))

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
