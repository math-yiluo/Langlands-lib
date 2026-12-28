import Langlands.Analysis.FiniteFunctionFlow
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite algebra maps, scalar restriction and finite-dimensional flows. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

open Langlands.Analysis

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  {X : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Multiplication by the image of each element of `R` acts through a scalar
on the values of a complex-linear map out of `S`. -/
def ScalarRestriction (p : R →ₐ[ℂ] S) (Ψ : S →ₗ[ℂ] V) : Prop :=
  ∀ r, ∃ c : ℂ, ∀ z, Ψ (p r * z) = c • Ψ z

/-- The same bound works for every scalar restriction, regardless of the scalars. -/
theorem exists_range_bound_of_finite (p : R →ₐ[ℂ] S) (hp : p.Finite) :
    ∃ b : ℕ, ∀ Ψ : S →ₗ[ℂ] V, ScalarRestriction p Ψ →
      FiniteDimensional ℂ (LinearMap.range Ψ) ∧ Module.finrank ℂ (LinearMap.range Ψ) ≤ b := by
  let : Algebra R S := p.toRingHom.toAlgebra
  let : Module.Finite R S := hp
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin (R := R) (M := S)
  refine ⟨n, fun Ψ hΨ => ?_⟩
  let W := Submodule.span ℂ (Set.range (Ψ ∘ u))
  have hsub : LinearMap.range Ψ ≤ W := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ Submodule.span R (Set.range u) := hu.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact (map_zero Ψ).symm ▸ W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      obtain ⟨c, hc⟩ := hΨ r
      change Ψ (p r * x) ∈ W
      rw [hc]
      exact W.smul_mem c hx
  have hfin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective hsub),
    (Submodule.finrank_mono hsub).trans ?_⟩
  exact (finrank_range_le_card (R := ℂ) (Ψ ∘ u)).trans_eq (Fintype.card_fin n)

/-- A finite-dimensional range closed under the given derivative is stable
under composition with the curves. -/
theorem comp_mem_range_of_derivative (Ψ : S →ₗ[ℂ] (X → ℂ))
    [FiniteDimensional ℂ (LinearMap.range Ψ)] (c : X → ℝ → X) (hzero : ∀ x, c x 0 = x)
    (w : S) (hder : ∀ (z : S) (x : X) (s : ℝ),
      HasDerivAt (fun t => Ψ z (c x t)) (Ψ (w * z) (c x s)) s) (z : S) (t : ℝ) :
    (fun x => Ψ z (c x t)) ∈ LinearMap.range Ψ := by
  obtain ⟨g, hg⟩ := Ψ.rangeRestrict.exists_rightInverse_of_surjective Ψ.range_rangeRestrict
  let D := Ψ.rangeRestrict ∘ₗ LinearMap.mulLeft ℂ w ∘ₗ g
  refine function_comp_flow_mem (LinearMap.range Ψ) (Module.finBasis ℂ _) D c hzero ?_
    (Ψ.rangeRestrict z) t
  intro x s f
  have he : Ψ (g f) = f.val := congrArg Subtype.val (show Ψ.rangeRestrict (g f) = f from
    LinearMap.congr_fun hg f)
  have hd := hder (g f) x s
  rw [he] at hd
  exact hd

end Langlands.TraceFormula.Ordinary
