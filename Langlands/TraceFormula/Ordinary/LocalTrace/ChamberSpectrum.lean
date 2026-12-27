import Langlands.TraceFormula.Ordinary.LocalTrace.RankOneChamberTrace
import Langlands.Representation.Plancherel.RationalOrbitSmoothFunctions
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Smoothness and support of rank-one chamber weights on twist orbits -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily Langlands.Plancherel Filter
open scoped ContDiff Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace

/-- A function smooth on each twist orbit and supported on a finite set of labels. -/
structure OrbitFunction (T J : Type*) [Fintype J] where
  val : T × (J → Circle) → ℂ
  labels : Finset T
  smooth : ∀ τ, IsSmoothFiniteTorusFunction (fun z => val (τ, z))
  outside : ∀ τ ∉ labels, ∀ z, val (τ, z) = 0

/-- Complex conjugation on the spectral functions of a local factor. -/
def OrbitFunction.conjugate {T J : Type*} [Fintype J] (b : OrbitFunction T J) :
    OrbitFunction T J where
  val p := conj (b.val p)
  labels := b.labels
  smooth τ := Complex.conjCLE.contDiff.comp (b.smooth τ)
  outside τ h z := by rw [b.outside τ h z, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {T J : Type*} [Fintype J]

/-- A chamber trace at each parameter, jointly smooth near the zero section of the
auxiliary variable and with vanishing chamber germs off finitely many orbits. -/
structure ChamberSpectrum (R : Finset E) (a : Submodule ℝ E) (T J : Type*) [Fintype J] where
  trace : T × (J → Circle) → ChamberTrace R a
  labels : Finset T
  smooth : ∀ τ S, S ∈ parabolics R a → ∀ x : J → ℝ,
    ContDiffAt ℝ ∞ (fun p : (J → ℝ) × StrongDual ℝ a =>
      (trace (τ, finiteTorusExp p.1)).chamber S p.2) (x, 0)
  outside : ∀ τ ∉ labels, ∀ z S, S ∈ parabolics R a →
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), (trace (τ, z)).chamber S Λ = 0

namespace ChamberSpectrum

variable (c : ChamberSpectrum R a T J)

private theorem exists_chamber (R : Finset E) (a : Submodule ℝ E) :
    (parabolics R a).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := exists_regular_point R a
  exact ⟨posSet R x, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, hx, rfl⟩⟩

/-- Restriction to the common trace at zero. -/
def plain : OrbitFunction T J where
  val p := (c.trace p).plain
  labels := c.labels
  smooth τ := by
    obtain ⟨S, hS⟩ := exists_chamber R a
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simp only [Function.comp_def, ← ChamberTrace.at_zero _ S hS]
    exact (c.smooth τ S hS x).comp x (contDiffAt_id.prodMk contDiffAt_const)
  outside τ h z := by
    obtain ⟨S, hS⟩ := exists_chamber R a
    rw [← (c.trace (τ, z)).at_zero S hS]
    exact (c.outside τ h z S hS).self_of_nhds

private theorem smooth_deriv (τ : T) {S : Finset E} (hS : S ∈ parabolics R a)
    (ξ : StrongDual ℝ a) (x : J → ℝ) :
    ContDiffAt ℝ ∞ (fun y : J → ℝ =>
      deriv (fun t : ℝ => (c.trace (τ, finiteTorusExp y)).chamber S (t • ξ)) 0) x := by
  let f := fun (y : J → ℝ) (t : ℝ) => (c.trace (τ, finiteTorusExp y)).chamber S (t • ξ)
  let L : (J → ℝ) × ℝ →L[ℝ] (J → ℝ) × StrongDual ℝ a :=
    (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ).prod
      ((ContinuousLinearMap.snd ℝ (J → ℝ) ℝ).smulRight ξ)
  have hL : L (x, 0) = (x, 0) := by simp [L]
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x, 0) := by
    have h := c.smooth τ S hS x
    rw [← hL] at h
    have hlin := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (J → ℝ) × ℝ)
      (F := (J → ℝ) × StrongDual ℝ a) (n := ∞) L
    exact h.comp (f := L) (x, 0) hlin.contDiffAt
  exact (ContDiffAt.fderiv (f := f) (g := fun _ => (0 : ℝ)) (m := ∞)
    hf contDiffAt_const (by simp)).clm_apply contDiffAt_const

variable (hR : IsRootSet R) (ha : IsLeviSpace R a)
  (hr : Module.finrank ℝ (relativeSpace R a) = 1)

include hR ha hr in
theorem smooth_weighted (τ : T) :
    IsSmoothFiniteTorusFunction (fun z => (c.trace (τ, z)).weighted) := by
  obtain ⟨ξ, hξ⟩ := (WeightedCharacter.dense_theta_domain hR ha).nonempty
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simp only [Function.comp_def, ChamberTrace.weighted_eq_sum_deriv _ hR ha hr hξ]
  apply ContDiffAt.sum
  intro S hS
  exact (c.smooth_deriv τ hS ξ x).mul contDiffAt_const

include hR ha hr in
theorem weighted_outside (τ : T) (h : τ ∉ c.labels) (z : J → Circle) :
    (c.trace (τ, z)).weighted = 0 := by
  obtain ⟨ξ, hξ⟩ := (WeightedCharacter.dense_theta_domain hR ha).nonempty
  rw [ChamberTrace.weighted_eq_sum_deriv _ hR ha hr hξ]
  refine Finset.sum_eq_zero fun S hS => ?_
  have ht : Tendsto (fun t : ℝ => t • ξ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := ξ))
  have he : (fun t : ℝ => (c.trace (τ, z)).chamber S (t • ξ)) =ᶠ[𝓝 0] fun _ => 0 :=
    ht.eventually (c.outside τ h z S hS)
  rw [he.deriv_eq, deriv_const, zero_mul]

/-- The rank-one weighted limit, with smoothness and orbit support inherited from the germ. -/
def weighted : OrbitFunction T J where
  val p := (c.trace p).weighted
  labels := c.labels
  smooth := c.smooth_weighted hR ha hr
  outside := c.weighted_outside hR ha hr

end ChamberSpectrum

end Langlands.TraceFormula.Ordinary.LocalTrace
