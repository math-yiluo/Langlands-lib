import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalDescent
import Langlands.HarmonicAnalysis.TorusFourierInversion
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Synthesis of a Schwartz test on a single twist orbit of the diagonal torus -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarishChandraSchwartz Langlands.Plancherel
open Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (π : Uniformizer F) (τ : PontryaginDual (normOne F)) (a : (Unit → ℤ) → ℂ)

/-- The inverse compact character times a sequence of lattice coefficients. -/
def wave (x : diagonal F) : ℂ :=
  a (fun _ => (π.diagonalSplit.symm x).1.toAdd) * conj (τ (π.diagonalSplit.symm x).2 : ℂ)

theorem wave_point (n : ℤ) (u : normOne F) :
    π.wave τ a (π.point n u) = a (fun _ => n) * conj (τ u : ℂ) := by
  rw [wave, point, ContinuousMulEquiv.symm_apply_apply]
  rfl

variable [LocallyCompactSpace F]

private theorem wave_level : ∃ K : CompactOpenSubgroup (diagonal F),
    IsBiInvariant K.toSubgroup (π.wave τ a) := by
  let χ := π.twist τ 1
  let U := {x : diagonal F | ‖(χ x : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have ho : IsOpen U := isOpen_lt
    ((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm continuous_const
  have h1 : (1 : diagonal F) ∈ U := by simp [U]
  obtain ⟨H, hH, hU⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (diagonal F)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U (ho.mem_nhds h1)
  have hh (x : diagonal F) (hx : x ∈ H) : (τ (π.diagonalSplit.symm x).2 : ℂ) = 1 := by
    have he : (χ x : ℂ) = 1 := by
      apply Langlands.complex_eq_one_of_forall_norm_pow_sub_one_lt
      intro n
      have hn := hU (H.pow_mem hx n)
      change ‖(χ (x ^ n) : ℂ) - 1‖ < (1 / 2 : ℝ) at hn
      simpa only [map_pow, Circle.coe_pow] using hn
    change ((τ (π.diagonalSplit.symm x).2 * ((1 : Unit → Circle) () ^
      (π.diagonalSplit.symm x).1.toAdd)⁻¹ : Circle) : ℂ) = 1 at he
    simpa using he
  have he (x : diagonal F) (hx : x ∈ H) : (π.diagonalSplit.symm x).1 = 1 := by
    obtain ⟨u, hu⟩ := π.le_compactUnits H.toSubgroup hH hx
    change π.point 0 u = x at hu
    rw [← hu, point, ContinuousMulEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨H, hH⟩, ?_⟩
  intro x hx y hy t
  simp only [wave, map_mul, Prod.fst_mul, Prod.snd_mul, he x hx, he y hy, one_mul, mul_one,
    Circle.coe_mul, hh x hx, hh y hy]

variable (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {b : (Unit → Circle) → ℂ} (hb : IsSmoothFiniteTorusFunction b)

omit [LocallyCompactSpace F] in
include hb in
private theorem wave_decay (r : ℝ) :
    nu (fun _ => 1) π.length r (π.wave τ (torusFourierCoeff ν b)) < ⊤ := by
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨M₀, h₀⟩ := exists_norm_le_of_isSmooth hb
  obtain ⟨M₁, h₁⟩ := exists_norm_le_of_isSmooth
    (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hb () k)
  let M := max M₀ M₁
  have hM : ∀ j z, ‖(torusPartialDeriv j)^[k] b z‖ ≤ M := by
    rintro ⟨⟩ z
    exact (h₁ z).trans (le_max_right _ _)
  let C := 2 ^ k * (1 + (Fintype.card Unit : ℝ)) * (M * ν.real Set.univ)
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le fun t => ?_) ENNReal.ofReal_lt_top
  obtain ⟨n, u, rfl⟩ := π.point_surjective t
  have h := norm_torusFourierCoeff_le_rpow ν hb hk
    (fun z => (h₀ z).trans (le_max_left _ M₁)) hM (fun _ => n)
  rw [pi_norm_const, Int.norm_eq_abs] at h
  rw [π.wave_point, weight, π.length_point, ← ofReal_norm, norm_mul,
    RCLike.norm_conj, Circle.norm_coe, mul_one, inv_one, one_mul,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1 + |(n : ℝ)|) ^ r)).trans_eq (by
    rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one])

variable {Z : Subgroup (normOne F)} {ζ : π.central Z →* Circle}
  (ρ : CompactTorus.Param Z (ζ.comp (π.includeCentral Z)))

omit [LocallyCompactSpace F] in
private theorem wave_equivariant : IsEquivariant (π.central Z) ζ (π.wave ρ.val a) := by
  intro z x
  obtain ⟨u, hu, he⟩ := z.property
  let v : Z := ⟨u, hu⟩
  have hz : π.includeCentral Z v = z := Subtype.ext he
  have hρ : ρ.val u = ζ z := (ρ.property v).trans (congrArg ζ hz)
  change π.point 0 u = z.val at he
  obtain ⟨n, t, rfl⟩ := π.point_surjective x
  rw [← he, ← π.point_mul, zero_add, π.wave_point, π.wave_point, map_mul, hρ, Circle.coe_mul,
    map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  ring

/-- Synthesis from the Fourier coefficients of a smooth function of the circle parameter. -/
def synthesize (hb : IsSmoothFiniteTorusFunction b) : π.Schwartz ζ := by
  refine ⟨π.wave ρ.val (torusFourierCoeff ν b), ?_⟩
  let : Nonempty (CompactOpenSubgroup (diagonal F)) := ⟨π.compactUnits⟩
  obtain ⟨K, hK⟩ := π.wave_level ρ.val (torusFourierCoeff ν b)
  exact CentralSchwartz.mem_submodule_iff.mpr
    ⟨K, ⟨hK, π.wave_decay ρ.val ν hb⟩, π.wave_equivariant _ ρ⟩

local notation "η" => (ζ.comp (π.includeCentral Z))

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

private theorem character_slice_synthesize (τ : CompactTorus.Param Z η) (n : Unit → ℤ) :
    CompactTorus.character ((π.slices (π.synthesize ν ρ hb)).slice n) μ τ =
      if τ = ρ then torusFourierCoeff ν b n else 0 := by
  let φ := CompactTorus.untwist ((π.slices (π.synthesize ν ρ hb)).slice n) τ
  have hφ (u : normOne F) : φ (QuotientGroup.mk u) =
      torusFourierCoeff ν b n * conj (ρ.val u : ℂ) * (τ.val u : ℂ) := by
    unfold φ
    rw [CompactTorus.untwist_mk]
    change π.wave ρ.val (torusFourierCoeff ν b) (π.point (n ()) u) * _ = _
    rw [π.wave_point, show (fun _ : Unit => n ()) = n by funext j; cases j; rfl]
  change (∫ q, φ q ∂μ) = _
  split
  · next h =>
      have he (q : normOne F ⧸ Z) : φ q = torusFourierCoeff ν b n := by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hφ, h, mul_assoc, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
          inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
      simp_rw [he]
      simp
  · next h =>
      by_contra hn
      apply h
      apply Subtype.ext
      apply PontryaginDual.ext
      intro u
      apply Subtype.ext
      change (τ.val u : ℂ) = (ρ.val u : ℂ)
      apply mul_right_cancel₀ hn
      have he (q : normOne F ⧸ Z) :
          (τ.val u : ℂ) * φ q = (ρ.val u : ℂ) * φ (QuotientGroup.mk u * q) := by
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_mul, hφ, hφ, map_mul, map_mul, Circle.coe_mul, Circle.coe_mul,
          map_mul, ← Circle.coe_inv_eq_conj (ρ.val u), Circle.coe_inv]
        field_simp [Circle.coe_ne_zero]
      rw [← integral_const_mul, show (fun q => (τ.val u : ℂ) * φ q) = _ from funext he,
        integral_const_mul, integral_mul_left_eq_self]

variable [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]

/-- The synthesized test vanishes spectrally off the specified orbit, and restricts to `b` on it. -/
theorem character_synthesize (τ : CompactTorus.Param Z η) (z : Unit → Circle) :
    π.character (π.synthesize ν ρ hb) μ (π.characters Z η (τ, z)) =
      if τ = ρ then b z else 0 := by
  rw [π.character_eq, LatticeTorus.transform, LatticeFourier.series]
  simp_rw [π.character_slice_synthesize ν hb ρ μ τ]
  by_cases h : τ = ρ
  · simpa [h] using (hasSum_torusFourierCoeff_mul_conj_of_isSmooth ν hb z).tsum_eq
  · simp [h]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
