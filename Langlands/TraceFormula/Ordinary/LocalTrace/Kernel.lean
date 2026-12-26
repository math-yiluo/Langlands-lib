import Langlands.TraceFormula.Ordinary.Products
import Langlands.TraceFormula.Ordinary.LocalTrace.ConstantTerm
import Mathlib.Analysis.Convex.Hull

/-! # The kernel, its truncation and Arthur's preliminary distribution

Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991), (2.1) p. 16, the truncation
`u(x, T)` and (3.3) on p. 21, and the constant term of Proposition 6.1 on p. 46; with the
central data and the test `f₁ × f̄₂` of *A stable trace formula III*, §6, p. 74. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped Classical

universe u v

namespace Langlands.TraceFormula.Ordinary.LocalTrace

section Kernel

variable {G : Type u} [Group G] {Z : Subgroup G} [MeasurableSpace (G ⧸ Z)]

/-- The kernel `K(x, y) = ∫_{G/Z} f₁(xu) conj(f₂(uy)) du` of the operator `R(f₁ × f̄₂)`, the
variable `u` running through the chosen representatives of the cosets of `Z`. -/
def kernel (ν : Measure (G ⧸ Z)) (f₁ f₂ : G → ℂ) (x y : G) : ℂ :=
  ∫ q, onQuotient (fun u => f₁ (x * u) * conj (f₂ (u * y))) q ∂ν

omit [MeasurableSpace (G ⧸ Z)] in
/-- For central `Z` and `ζ`-equivariant `f₁`, `f₂` (that is, `fᵢ (z x) = ζ(z)⁻¹ fᵢ x`), the
integrand of the kernel is invariant under `Z`, so the kernel does not depend on the chosen
representatives. -/
theorem isEquivariant_kernelIntegrand (hZ : Z ≤ Subgroup.center G) {ζ : Z →* Circle}
    {f₁ f₂ : G → ℂ} (h₁ : IsEquivariant Z ζ f₁) (h₂ : IsEquivariant Z ζ f₂) (x y : G) :
    IsEquivariant Z 1 (fun u => f₁ (x * u) * conj (f₂ (u * y))) := by
  have h₁' : IsEquivariant Z ζ (fun u => f₁ (x * u)) := by
    intro z u
    have hc : x * z.val = z.val * x := Subgroup.mem_center_iff.mp (hZ z.2) x
    simp only
    rw [← mul_assoc, hc, mul_assoc, h₁ z (x * u)]
  have h₂' : IsEquivariant Z ζ (fun u => f₂ (u * y)) := by
    intro z u
    simp only
    rw [mul_assoc, h₂ z (u * y)]
  exact h₁'.mul_conj h₂'

/-- For central normal `Z` and `ζ`-equivariant `f₁`, `f₂`, the kernel may be computed with any
section `s` of `G → G ⧸ Z`. -/
theorem kernel_eq_of_isEquivariant [Z.Normal] (hZ : Z ≤ Subgroup.center G) {ζ : Z →* Circle}
    {f₁ f₂ : G → ℂ} (h₁ : IsEquivariant Z ζ f₁) (h₂ : IsEquivariant Z ζ f₂)
    (ν : Measure (G ⧸ Z)) (x y : G) (s : G ⧸ Z → G) (hs : ∀ q, (s q : G ⧸ Z) = q) :
    kernel ν f₁ f₂ x y = ∫ q, f₁ (x * s q) * conj (f₂ (s q * y)) ∂ν := by
  unfold kernel
  congr 1
  funext q
  conv_lhs => rw [← hs q]
  exact onQuotient_mk (isEquivariant_kernelIntegrand hZ h₁ h₂ x y) (s q)

end Kernel

/-- The data of Arthur's truncation: a maximal compact subgroup `K`, the minimal Levi subgroup
`M₀(F)`, the map `H₀` from `M₀(F)` to `𝔞₀/𝔞_G` (here the real space `W`), and the Weyl group
`W₀` acting on `W`. -/
structure TruncationData (G : Type u) [Group G] (W : Type v) [AddCommGroup W] [Module ℝ W] where
  /-- The maximal compact subgroup `K`. -/
  K : Subgroup G
  /-- The minimal Levi subgroup `M₀(F)`. -/
  M₀ : Subgroup G
  /-- The map `H₀ : M₀(F) → 𝔞₀/𝔞_G`. -/
  height : M₀ → W
  /-- The Weyl group `W₀` of `(G, A₀)`, acting on `𝔞₀/𝔞_G`. -/
  weyl : Finset (W →ₗ[ℝ] W)

namespace TruncationData

variable {G : Type u} [Group G] {W : Type v} [AddCommGroup W] [Module ℝ W]
  (D : TruncationData G W)

/-- The convex hull `S_{M₀}(T)` of the points `wT`, `w ∈ W₀`. -/
def hull (T : W) : Set W :=
  convexHull ℝ ((fun w : W →ₗ[ℝ] W => w T) '' (D.weyl : Set (W →ₗ[ℝ] W)))

/-- The points `x = k₁ m k₂` with `k₁, k₂ ∈ K`, `m ∈ M₀(F)` and `H₀(m) ∈ S_{M₀}(T)`. -/
def truncationSet (T : W) : Set G :=
  {x | ∃ k₁ ∈ D.K, ∃ k₂ ∈ D.K, ∃ m : D.M₀, x = k₁ * m * k₂ ∧ D.height m ∈ D.hull T}

/-- The truncation function `u(x, T)`, the characteristic function of `truncationSet T`. -/
def truncation (T : W) : G → ℂ :=
  (D.truncationSet T).indicator 1

theorem truncation_apply (T : W) (x : G) :
    D.truncation T x = if x ∈ D.truncationSet T then 1 else 0 := by
  simp [truncation, Set.indicator_apply]

end TruncationData

section Truncated

variable {G : Type u} [Group G] {Z C : Subgroup G} [MeasurableSpace (G ⧸ Z)]
  [MeasurableSpace (G ⧸ C)]

/-- The truncated kernel `K^T(f) = ∫_{G/C} K(x, x) u(x, T) dx` of Arthur's (3.3), for the
central subgroup `C = A_G(F) Z(F)`, the variable `x` running through the chosen representatives
of the cosets of `C`. -/
def truncatedKernel {W : Type v} [AddCommGroup W] [Module ℝ W] (ν : Measure (G ⧸ Z))
    (νC : Measure (G ⧸ C)) (D : TruncationData G W) (f₁ f₂ : G → ℂ) (T : W) : ℂ :=
  ∫ q, onQuotient (fun x => kernel ν f₁ f₂ x x * D.truncation T x) q ∂νC

/-- The preliminary distribution `J̃(f₁ × f̄₂)` of Proposition 6.1. In positive rank use
the selected constant term of `K^T(f)` along the regular region. Its intended interpretation
requires existence and uniqueness. In rank zero take the single value at `T = 0`.
The proper-parabolic corrections of (12.13) and (12.16) are separate. -/
def localDistribution {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ν : Measure (G ⧸ Z)) (νC : Measure (G ⧸ C)) (D : TruncationData G W) (Λ : AddSubgroup W)
    {ι : Type*} (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) (f₁ f₂ : G → ℂ) : ℂ :=
  if Subsingleton W then truncatedKernel ν νC D f₁ f₂ 0
  else constantTerm Λ (regionFilter Λ α δ) fun T : Λ => truncatedKernel ν νC D f₁ f₂ T

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (ν : Measure (G ⧸ Z)) (νC : Measure (G ⧸ C)) (D : TruncationData G W) (Λ : AddSubgroup W)
  {ι : Type*} (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) (f₁ f₂ : G → ℂ)

theorem localDistribution_of_subsingleton [Subsingleton W] :
    localDistribution ν νC D Λ α δ f₁ f₂ = truncatedKernel ν νC D f₁ f₂ 0 :=
  ite_eq_left (inferInstance : Subsingleton W)

theorem localDistribution_eq_of_hasConstantTerm [Nontrivial W] {c : ℂ}
    (hu : UniqueConstantTerm Λ (regionFilter Λ α δ))
    (hc : HasConstantTerm Λ (regionFilter Λ α δ)
      (fun T : Λ => truncatedKernel ν νC D f₁ f₂ T) c) :
    localDistribution ν νC D Λ α δ f₁ f₂ = c := by
  rw [localDistribution, ite_eq_right (not_subsingleton W)]
  exact constantTerm_eq hu hc

end Truncated

end Langlands.TraceFormula.Ordinary.LocalTrace
