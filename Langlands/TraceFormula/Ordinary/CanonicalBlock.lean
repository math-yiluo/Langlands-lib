import Langlands.TraceFormula.Ordinary.IntertwiningBlock
import Langlands.TraceFormula.Ordinary.PhaseFactors

/-! # Forward intertwining operators and the canonical density shift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Langlands.GMFamily Filter
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {p : X → Y} {s : Set X}

namespace ChamberSplitting

open OutsideSplitting OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {P : Finset E} {q : Factors E} {u : X → E}

/-- Product of the rank-one forward normalizing factors at the translated parameter. -/
def forwardFactor (a : Submodule ℝ E) (P : Finset E) (q : Factors E) (x : E) : Family a :=
  rootProduct a P (fun _ _ => 1) (fun α v => q.neg α (coord a x α + v))

/-- Product of the inverse pairs at the translated parameter. -/
def densityFactor (a : Submodule ℝ E) (P : Finset E) (q : Factors E) (x : E) : Family a :=
  rootProduct a P (fun _ _ => 1) (fun α v =>
    (q.pos α (coord a x α + v) * q.neg α (coord a x α + v))⁻¹)

/-- Relative density at half the increment. -/
def densityShift (a : Submodule ℝ E) (P : Finset E) (q : Factors E) (x : E) : Family a :=
  fun Q Λ => (densityFactor a P q x Q 0)⁻¹ * densityFactor a P q x Q ((1 / 2 : ℝ) • Λ)

theorem fixedRatios_eq (x : E) (Q : Finset E) (Λ : StrongDual ℝ a) :
    fixedRatios a P q x Q Λ = (forwardFactor a P q x Q 0)⁻¹ * forwardFactor a P q x Q Λ *
      densityShift a P q x Q Λ := by
  unfold fixedRatios forwardFactor densityShift densityFactor rootProduct
  simp only [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  by_cases h : α ∈ Q
  · simp [h]
  · simp only [h, ite_false, half, shift, zero_apply, add_zero,
      smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, mul_inv_rev]
    ring

theorem PhaseFactors.forward_regular (h : PhaseFactors p s a P q u) {x : X} (hx : x ∈ s)
    (Q : Finset E) : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), forwardFactor a P q (u x) Q Λ ≠ 0 := by
  have he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ P,
      q.neg α (coord a (u x) α + Λ (restrictedRoot a α)) ≠ 0 := by
    refine (eventually_all_finset P).mpr fun α hα => ?_
    obtain ⟨_, _, hr⟩ := h α hα
    obtain ⟨_, _, ha, hn, _⟩ := hr x hx
    have ht : Tendsto (fun Λ : StrongDual ℝ a => coord a (u x) α + Λ (restrictedRoot a α))
        (𝓝 0) (𝓝 (coord a (u x) α)) := by
      have hc : Continuous (fun Λ : StrongDual ℝ a => coord a (u x) α + Λ (restrictedRoot a α)) :=
        continuous_const.add (ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)).continuous
      simpa using hc.tendsto 0
    exact ht.eventually (ha.continuousAt.eventually_ne hn)
  filter_upwards [he] with Λ hΛ
  refine Finset.prod_ne_zero_iff.mpr fun α hα => ?_
  by_cases hm : α ∈ Q
  · simp [hm]
  · simpa only [hm, ite_false] using hΛ α hα

end ChamberSplitting

universe v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The forward operator `J` acts on a finite block by a scalar `r` times
a normalized matrix. The given action `z` is the canonical family evaluated
on `y`, as tested by `J` at the center, with relative density `μ`. -/
structure CanonicalBlock (p : X → Y) (s : Set X) (r μ : X → ℝ → ℂ)
    (y : H) (z : X → ℝ → H) where
  n : ℕ
  matrix : X → ℝ → Matrix (Fin n) (Fin n) ℂ
  block : UnitaryBlock p matrix
  source : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H
  vector : EuclideanSpace ℂ (Fin n)
  input : source vector = y
  K : Type v
  [add : AddCommGroup K]
  [module : Module ℂ K]
  target : X → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] K
  J : X → ℝ → H →ₗ[ℂ] K
  injective : ∀ x ∈ s, Function.Injective (J x 0)
  onBlock : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u,
    J x t (source u) = r x t • target x (Matrix.toEuclideanLin (matrix x t) u)
  action : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), J x 0 (z x t) = μ x t • J x t y

namespace CanonicalBlock

attribute [local instance] add module

variable {r μ g : X → ℝ → ℂ} {y : H} {z : X → ℝ → H}

def normalized (B : CanonicalBlock p s r μ y z)
    (hr : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), r x t ≠ 0)
    (hg : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), g x t = (r x 0)⁻¹ * r x t * μ x t) :
    IntertwiningBlock p s g y z where
  n := B.n
  matrix := B.matrix
  block := B.block
  source := B.source
  vector := B.vector
  input := B.input
  K := B.K
  target := B.target
  forward x t := (r x t)⁻¹ • B.J x t
  injective x hx := by
    intro v w he
    exact B.injective x hx (smul_right_injective _ (inv_ne_zero (hr x hx).self_of_nhds) he)
  onBlock x hx := by
    filter_upwards [B.onBlock x hx, hr x hx] with t he hn u
    rw [LinearMap.smul_apply, he u, inv_smul_smul₀ hn]
  action x hx := by
    filter_upwards [B.action x hx, hr x hx, hg x hx] with t he hn h
    rw [LinearMap.smul_apply, LinearMap.smul_apply, he, h, smul_smul, smul_smul]
    congr 1
    field_simp

end CanonicalBlock

namespace ChamberSplitting

open OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {P : Finset E} {q : Factors E} {u : X → E} {y : H} {z : X → ℝ → H}

/-- Normalize along a path of increments through zero. The scalar agrees
on the regular set with the one entering the chamber ray estimates. -/
def PhaseFactors.normalize (h : PhaseFactors p s a P q u) (Q : Finset E)
    (w : ℝ → StrongDual ℝ a) (hw : ContinuousAt w 0) (h0 : w 0 = 0)
    (B : CanonicalBlock p s (fun x t => forwardFactor a P q (u x) Q (w t))
      (fun x t => densityShift a P q (u x) Q (w t)) y z) :
    IntertwiningBlock p s (fun x t => (h.shifts x).fixed a Q (w t)) y z := by
  refine B.normalized ?_ ?_
  · intro x hx
    have ht : Tendsto w (𝓝 0) (𝓝 0) := h0 ▸ hw.tendsto
    exact ht.eventually (h.forward_regular hx Q)
  · intro x hx
    filter_upwards with t
    rw [h.fixed x hx, h0, fixedRatios_eq]

end ChamberSplitting
end Langlands.TraceFormula.Ordinary
