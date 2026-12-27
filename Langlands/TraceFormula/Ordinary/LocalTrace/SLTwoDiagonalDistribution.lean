import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalTrace
import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeTorusOrbits

/-! The truncated distribution on the split diagonal torus. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {Z : Subgroup (normOne F)}
  {ζ : π.central Z →* Circle} (f g : π.Schwartz ζ)

local notation "M" => (diagonal F ⧸ π.central Z)
local notation "C₀" => (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))
local notation "η" => (ζ.comp (π.includeCentral Z))

theorem diagonal_integrand (x : diagonal F) (q : M) :
    onQuotient (fun u => f (x * u) * conj (g (u * x))) q =
      π.orbital f g (QuotientGroup.mk x * q) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu : u * x = x * u := by
    obtain ⟨a, rfl⟩ := (diagonalEquiv (F := F)).surjective u
    obtain ⟨b, rfl⟩ := (diagonalEquiv (F := F)).surjective x
    rw [← map_mul, ← map_mul, mul_comm]
  rw [onQuotient_mk (isEquivariant_kernelIntegrand (π.central_le Z) f.isEquivariant
    g.isEquivariant x x), ← QuotientGroup.mk_mul, π.orbital_mk, hu]

/-- The relative truncation space of the torus is zero. -/
def truncationData : TruncationData (diagonal F) (Fin 0 → ℝ) where
  K := π.compactUnits.toSubgroup
  M₀ := ⊤
  height _ := 0
  weyl := {1}

theorem le_compactUnits (H : Subgroup (diagonal F)) (hH : IsCompact (H : Set (diagonal F))) :
    H ≤ π.truncationData.K := by
  intro x hx
  obtain ⟨n, u, rfl⟩ := π.point_surjective x
  suffices n = 0 by subst n; exact ⟨u, rfl⟩
  by_contra hn
  have hinj : Function.Injective (fun k : ℤ => k * n) := fun _ _ h => mul_right_cancel₀ hn h
  have hfin := (hH.image π.diagonalSplit.symm.continuous.fst).finite_of_discrete
  apply (Set.infinite_range_of_injective hinj)
  apply (hfin.image Multiplicative.toAdd).subset
  rintro _ ⟨k, rfl⟩
  refine ⟨_, ⟨_, H.zpow_mem hx k, rfl⟩, ?_⟩
  change (π.diagonalSplit.symm (π.point n u ^ k)).1.toAdd = k * n
  rw [map_zpow, point, ContinuousMulEquiv.symm_apply_apply]
  change ((Multiplicative.ofAdd n) ^ k).toAdd = k * n
  rw [← ofAdd_zsmul, zsmul_eq_mul]
  rfl

theorem truncation_one (T : Fin 0 → ℝ) (x : diagonal F) :
    π.truncationData.truncation T x = 1 := by
  rw [TruncationData.truncation_apply, ite_eq_left]
  refine ⟨1, π.truncationData.K.one_mem, 1, π.truncationData.K.one_mem,
    ⟨x, show x ∈ (⊤ : Subgroup (diagonal F)) from trivial⟩, by simp, ?_⟩
  exact subset_convexHull ℝ _ ⟨1, Finset.mem_singleton_self _, Subsingleton.elim _ _⟩

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [μ.IsMulLeftInvariant]

theorem kernel_eq (x : diagonal F) :
    kernel (π.diagonalMeasure Z μ) f g x x = ∫ q, π.orbital f g q ∂π.diagonalMeasure Z μ := by
  simp only [kernel, π.diagonal_integrand]
  exact integral_mul_left_eq_self _ _

theorem truncated_integrand (T : Fin 0 → ℝ) (q : C₀) :
    onQuotient (fun x => kernel (π.diagonalMeasure Z μ) f g x x * π.truncationData.truncation T x) q =
      ∫ p, π.orbital f g p ∂π.diagonalMeasure Z μ := by
  rw [onQuotient, π.kernel_eq, π.truncation_one, mul_one]

variable [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]

/-- Truncation of the central kernel, with unit mass on the quotient by the split centre. -/
def distribution : ℂ :=
  localDistribution (π.diagonalMeasure Z μ) (Measure.dirac (1 : C₀)) π.truncationData
    ⊥ (fun _ : Empty => 0) 1 f g

theorem integrable_truncation (T : Fin 0 → ℝ) :
    Integrable (onQuotient (fun x => kernel (π.diagonalMeasure Z μ) f g x x *
      π.truncationData.truncation T x)) (Measure.dirac (1 : C₀)) := by
  simp only [show (onQuotient (fun x => kernel (π.diagonalMeasure Z μ) f g x x *
    π.truncationData.truncation T x) : C₀ → ℂ) = fun _ => ∫ p, π.orbital f g p ∂π.diagonalMeasure Z μ
    from funext (π.truncated_integrand f g μ T)]
  exact integrable_const _

theorem distribution_eq : π.distribution f g μ = ∫ p, π.orbital f g p ∂π.diagonalMeasure Z μ := by
  rw [distribution, localDistribution_of_subsingleton, truncatedKernel]
  simp only [π.truncated_integrand f g μ, integral_const, probReal_univ, one_smul]

variable [IsProbabilityMeasure μ]

omit [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))] in
theorem integrable_kernel (x : diagonal F) :
    Integrable (onQuotient (fun u => f (x * u) * conj (g (u * x)))) (π.diagonalMeasure Z μ) := by
  rw [show (onQuotient (fun u => f (x * u) * conj (g (u * x))) : M → ℂ) =
    fun q => π.orbital f g (QuotientGroup.mk x * q) from funext (π.diagonal_integrand f g x)]
  exact (measurePreserving_mul_left (π.diagonalMeasure Z μ) (QuotientGroup.mk x)).integrable_comp_of_integrable
    (π.orbital_integral f g μ).1

variable [μ.WeaklyRegular]
  [MeasurableSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem distribution_spectral (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ) :
    Integrable (Function.uncurry (π.spectral f g μ)) (LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν) ∧
    π.distribution f g μ = ∫ p, π.spectral f g μ p.1 p.2
      ∂LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν := by
  rw [π.distribution_eq, (π.orbital_integral f g μ).2]
  have h := LatticeTorus.integral_density (π.slices f) (π.slices g) μ ν hZ
    (hζ.comp (π.continuous_includeCentral Z))
  have he : π.spectral f g μ = LatticeTorus.density (π.slices f) (π.slices g) μ :=
    funext (π.spectral_eq f g μ)
  rw [he]
  exact ⟨h.1, h.2.symm⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
