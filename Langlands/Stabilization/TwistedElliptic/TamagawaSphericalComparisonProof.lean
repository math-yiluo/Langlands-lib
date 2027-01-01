import Langlands.Stabilization.TwistedElliptic.TamagawaSphericalComparison

/-! # Specializing a local Hecke comparison to powers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
open Hecke.HeckeAlgebra

universe u

namespace TraceDensity

/-- A bimodule identity for the global test gives all powers, including the unit
of the corner, without requiring a unital representation on the ambient space. -/
theorem GaugeLevel.HasCornerTrace.powers {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}
    {a : GaugeLevel A d} {D : Set (AdelicGroupPoints F A)}
    {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [ν.IsHaarMeasure]
    {K : OpenSubgroup L} {hK : IsCompact (K : Set L)} {r : Corner ν K hK → ℝ}
    (h : a.HasCornerTrace D ν K hK r) (b : Corner ν K hK)
    (hb : (∫ x, ‖b x‖ ∂ν) ≤ 1) :
    a.HasPowerTrace D (fun k => (((star b * b) ^ k) 1).re)
      (fun k => r ((star b * b) ^ k)) := by
  obtain ⟨R, T, g, hR, hmul, hg⟩ := h
  let p := star b * b
  have hp : R p = star (R b) * R b := by
    unfold p
    rw [(hmul _ _).1, (hR b).1]
  have hu : Commute (T 1) (R p) := by
    show T 1 * R p = R p * T 1
    rw [← (hmul 1 p).2.1, ← (hmul p 1).2.2, one_mul, mul_one]
  have hpow (k : ℕ) : T 1 * R p ^ k = T (p ^ k) := by
    induction k with
    | zero => rw [pow_zero, mul_one, pow_zero]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, ← (hmul _ _).2.1, pow_succ]
  refine ⟨T 1, R p, fun k => g (p ^ k), (hg 1).1, hu, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    exact (IsSelfAdjoint.star_mul_self (R b)).isSymmetric
  · have hle := (hR b).2.trans hb
    rw [hp]
    refine (norm_mul_le _ _).trans ?_
    have hstar : ‖star (R b)‖ = ‖R b‖ := ContinuousLinearMap.adjoint.norm_map (R b)
    rw [hstar]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans hle
  · intro x
    rw [hp]
    change 0 ≤ (inner ℂ x (ContinuousLinearMap.adjoint (R b) (R b x))).re
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ) (x := R b x)
  · intro k
    rw [hpow k]
    exact (hg (p ^ k)).2

end TraceDensity

/-- Choose a place with both local moments and global comparison, and specialize
both global test families to the same powers at this place. -/
theorem sphericalComparisonReduction : SphericalComparisonReductionStatement.{u} := by
  intro hlocal hglobal hH F _ _ A d a hA hn ha ih Q e a₀ ha₀ D D₀ hD hD₀
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨v, ⟨ν, hν, K, hK, b, hvol, hb, hm⟩, hcomp⟩ :=
    ((hlocal hA hn).and_eventually (hglobal hH a hA hn ha ih Q a₀ ha₀ D D₀ hD hD₀)).exists
  obtain ⟨r, hr, hr₀⟩ := hcomp ν K hK hvol
  exact ⟨_, _, hm, hr.powers b hb, hr₀.powers b hb⟩

end Langlands.Stabilization.TwistedElliptic
