import Langlands.TraceFormula.Ordinary.LocalTrace.CompactCentralDual
import Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorusFourier
import Langlands.TraceFormula.Ordinary.LocalTrace.Kernel

/-! # Central kernel and character expansion for tori compact modulo the centre data -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate Classical

universe u v

namespace Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Continuous tests with the inverse character transformation law. -/
structure Test (Z : Subgroup G) (ζ : Z →* Circle) where
  val : G → ℂ
  continuous : Continuous val
  equivariant : IsEquivariant Z ζ val

variable {Z : Subgroup G} {ζ : Z →* Circle} (f g : Test Z ζ)

/-- The continuous function underlying a nonarchimedean Hecke test. -/
def Test.ofHecke {ω : Hecke.SmoothUnitaryCharacter Z} (φ : NonarchimedeanHecke Z ω) :
    Test Z ω.toMonoidHom :=
  ⟨φ, φ.locallyConstant.continuous, φ.isEquivariant⟩

/-- The continuous function underlying a nonarchimedean central Schwartz test. -/
def Test.ofSchwartz [IsTopologicalGroup G] [Nonempty (HarishChandraSchwartz.CompactOpenSubgroup G)]
    {Ξ σ : G → ℝ} (φ : CentralSchwartz Ξ σ Z ζ) : Test Z ζ :=
  ⟨φ, by
    obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp φ.coe_mem
    exact (CentralSchwartz.mem_levelSubmodule_iff.mp hK).1.isLocallyConstant
      (K := K) |>.continuous, φ.isEquivariant⟩

private theorem continuous_quotient {φ : G → ℂ} (hc : Continuous φ) (he : IsEquivariant Z 1 φ) :
    Continuous (onQuotient φ : G ⧸ Z → ℂ) := by
  rw [(QuotientGroup.isQuotientMap_mk Z).continuous_iff]
  simpa only [Function.comp_def, onQuotient_mk he] using hc

/-- The diagonal orbital term on the quotient by `Z`. -/
def orbital : C(G ⧸ Z, ℂ) :=
  ⟨onQuotient (fun x => f.val x * conj (g.val x)),
    continuous_quotient (f.continuous.mul (continuous_star.comp g.continuous))
      (f.equivariant.mul_conj g.equivariant)⟩

theorem orbital_mk (x : G) :
    orbital f g (QuotientGroup.mk x) = f.val x * conj (g.val x) :=
  onQuotient_mk (f.equivariant.mul_conj g.equivariant) x

theorem equivariant_untwist (ω : Param Z ζ) :
    IsEquivariant Z 1 (fun x => f.val x * (ω.val x : ℂ)) := by
  intro z x
  simp only [f.equivariant z x, map_mul, ω.property, Circle.coe_mul, MonoidHom.one_apply,
    Circle.coe_one, inv_one, one_mul, mul_mul_mul_comm (ζ z : ℂ)⁻¹ (f.val x),
    inv_mul_cancel₀ (Circle.coe_ne_zero _)]

/-- Multiply by an extension of `ζ` before descending. -/
def untwist (ω : Param Z ζ) : C(G ⧸ Z, ℂ) :=
  ⟨onQuotient (fun x => f.val x * (ω.val x : ℂ)),
    continuous_quotient (f.continuous.mul (continuous_subtype_val.comp ω.val.continuous))
      (equivariant_untwist f ω)⟩

theorem untwist_mk (ω : Param Z ζ) (x : G) :
    untwist f ω (QuotientGroup.mk x) = f.val x * (ω.val x : ℂ) :=
  onQuotient_mk (equivariant_untwist f ω) x

theorem untwist_mul_conj (ω : Param Z ζ) (q : G ⧸ Z) :
    untwist f ω q * conj (untwist g ω q) = orbital f g q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [untwist_mk, untwist_mk, orbital_mk, map_mul, mul_mul_mul_comm,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one]

variable [MeasurableSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))

/-- The character of the test integrated modulo the prescribed central subgroup. -/
def character (τ : Param Z ζ) : ℂ := ∫ q, untwist f τ q ∂μ

/-- The spectral density on the central character fibre. -/
def spectral (τ : Param Z ζ) : ℂ := character f μ τ * conj (character g μ τ)

theorem character_parameters (ω : Param Z ζ) (χ : PontryaginDual (G ⧸ Z)) :
    character f μ (parameters Z ζ ω χ) = trace μ (untwist f ω) χ := by
  unfold character trace
  congr 1
  funext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [untwist_mk, untwist_mk, parameters_apply, Circle.coe_mul, mul_assoc]

section Fourier

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace (G ⧸ Z)]
  [BorelSpace (G ⧸ Z)] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

theorem hasSum_spectral (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    HasSum (spectral f g μ) (∫ q, orbital f g q ∂μ) := by
  obtain ⟨ω, hω⟩ := exists_extension Z ζ hZ hζ
  let τ : Param Z ζ := ⟨ω, hω⟩
  apply (parameters Z ζ τ).hasSum_iff.mp
  have h := hasSum_diagonal μ (untwist f τ) (untwist g τ)
  simp only [untwist_mul_conj] at h
  refine h.congr_fun fun χ => ?_
  rw [Function.comp_apply, spectral, character_parameters, character_parameters, diagonal]

variable [MeasurableSpace (Param Z ζ)] [MeasurableSingletonClass (Param Z ζ)]

theorem integrable_spectral (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    Integrable (spectral f g μ) Measure.count :=
  integrable_count_iff.mpr (hasSum_spectral f g μ hZ hζ).summable.norm

theorem integral_spectral (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    ∫ τ, spectral f g μ τ ∂Measure.count = ∫ q, orbital f g q ∂μ := by
  rw [Measure.count, integral_sum_measure (integrable_spectral f g μ hZ hζ)]
  simpa only [integral_dirac] using (hasSum_spectral f g μ hZ hζ).tsum_eq

end Fourier

section Kernel

variable [IsTopologicalGroup G] [BorelSpace (G ⧸ Z)] [μ.IsMulLeftInvariant]

omit [MeasurableSpace (G ⧸ Z)] [IsTopologicalGroup G] [BorelSpace (G ⧸ Z)] in
theorem diagonal_integrand (x : G) (q : G ⧸ Z) :
    onQuotient (fun u => f.val (x * u) * conj (g.val (u * x))) q =
      orbital f g (QuotientGroup.mk x * q) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hZ : Z ≤ Subgroup.center G := fun _ _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  rw [onQuotient_mk (isEquivariant_kernelIntegrand hZ f.equivariant g.equivariant x x),
    ← QuotientGroup.mk_mul, orbital_mk, mul_comm u x]

theorem kernel_eq (x : G) :
    kernel μ f.val g.val x x = ∫ q, orbital f g q ∂μ := by
  simp only [kernel, diagonal_integrand]
  exact integral_mul_left_eq_self _ _

variable [CompactSpace (G ⧸ Z)] [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem integrable_orbital : Integrable (orbital f g) μ :=
  (orbital f g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem integrable_untwist (τ : Param Z ζ) : Integrable (untwist f τ) μ :=
  (untwist f τ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [μ.IsMulLeftInvariant] in
theorem integrable_kernel (x : G) :
    Integrable (onQuotient (fun u => f.val (x * u) * conj (g.val (u * x)))) μ := by
  simp only [show (onQuotient (fun u => f.val (x * u) * conj (g.val (u * x))) : G ⧸ Z → ℂ) =
    fun q => orbital f g (QuotientGroup.mk x * q) from funext (diagonal_integrand f g x)]
  exact ((orbital f g).continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Kernel

section Truncation

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W] [Subsingleton W]
  (D : TruncationData G W) (hM : D.M₀ = ⊤) (hw : D.weyl.Nonempty)
include hM hw

omit [TopologicalSpace G] in
theorem truncation_one (T : W) (x : G) : D.truncation T x = 1 := by
  rw [D.truncation_apply, ite_eq_left]
  refine ⟨1, D.K.one_mem, 1, D.K.one_mem, ⟨x, by rw [hM]; trivial⟩, by simp, ?_⟩
  obtain ⟨w, h⟩ := hw
  exact subset_convexHull ℝ _ ⟨w, h, Subsingleton.elim _ _⟩

variable {C : Subgroup G} [MeasurableSpace (G ⧸ C)] (ν : Measure (G ⧸ C))
  [IsProbabilityMeasure ν] [IsTopologicalGroup G] [BorelSpace (G ⧸ Z)] [μ.IsMulLeftInvariant]

omit [MeasurableSpace (G ⧸ C)] in
theorem truncated_integrand (T : W) (q : G ⧸ C) :
    onQuotient (fun x => kernel μ f.val g.val x x * D.truncation T x) q =
      ∫ p, orbital f g p ∂μ := by
  rw [onQuotient, kernel_eq, truncation_one D hM hw, mul_one]

theorem integrable_truncation (T : W) :
    Integrable (onQuotient (fun x => kernel μ f.val g.val x x * D.truncation T x)) ν := by
  rw [show (onQuotient (fun x => kernel μ f.val g.val x x * D.truncation T x) : G ⧸ C → ℂ) =
    fun _ => ∫ p, orbital f g p ∂μ from funext (truncated_integrand f g μ D hM hw T)]
  exact integrable_const _

theorem distribution_eq (Λ : AddSubgroup W) {ι : Type*} (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) :
    localDistribution μ ν D Λ α δ f.val g.val = ∫ p, orbital f g p ∂μ := by
  rw [localDistribution_of_subsingleton, truncatedKernel]
  simp only [truncated_integrand f g μ D hM hw, integral_const, probReal_univ, one_smul]

end Truncation

end Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus
