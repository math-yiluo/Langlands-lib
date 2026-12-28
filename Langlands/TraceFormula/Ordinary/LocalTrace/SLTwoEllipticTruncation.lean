import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticSupport

/-! # Exact stabilization for elliptically supported tests -/

noncomputable section

open Matrix MeasureTheory Filter ComplexConjugate
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Projection of the support of the product onto the conjugating variable. -/
def conjugatingSupport (f₁ f₂ : G → ℂ) : Set G := Prod.snd '' tsupport (ellipticDensity f₁ f₂)

theorem notMem_ellipticSet_diagonal (γ : diagonal F) : γ.val ∉ ellipticSet F := by
  intro hx
  have h := γ.val.property
  rw [det_fin_two, γ.property.1, zero_mul, sub_zero] at h
  apply hx (γ.val.val 0 0)
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
  linear_combination -h

theorem eq_zero_on_split {f : G → ℂ} (he : tsupport f ⊆ ellipticSet F)
    (γ : diagonal F) (x : G) : f (x * γ.val * x⁻¹) = 0 := by
  by_contra h
  have hx := conjugate_mem_ellipticSet (he (subset_tsupport f h)) x
  exact notMem_ellipticSet_diagonal γ (by simpa [mul_assoc] using hx)

variable [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ}
  (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk₁ : HasCompactSupport f₁)
  (hk₂ : HasCompactSupport f₂) (he₁ : IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₁)
  (he₂ : IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₂) (he : tsupport f₁ ⊆ ellipticSet F)

omit [MeasurableSpace G] [BorelSpace G] in
include hk₁ hk₂ he in
theorem isCompact_conjugatingSupport : IsCompact (conjugatingSupport f₁ f₂) :=
  (hasCompactSupport_ellipticDensity hk₁ hk₂ he).isCompact.image continuous_snd

include h₁ h₂ hk₁ he₁ he₂ he in
/-- Any Cartan cutoff covering the conjugating support already gives the full elliptic term. -/
theorem truncatedKernel_eq_ellipticTerm {T : ℝ}
    (hT : conjugatingSupport f₁ f₂ ⊆ (truncationData F).truncationSet T) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    truncatedKernel ν ν (truncationData F) f₁ f₂ T = ellipticTerm F dg f₁ f₂ := by
  dsimp only
  rw [truncatedKernel_eq_groupTruncation dg h₁ h₂ hk₁ he₁ he₂, groupTruncation, ellipticTerm,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    by_cases h : ellipticDensity f₁ f₂ (x,y) = 0
    · change ellipticDensity f₁ f₂ (x,y) * _ = ellipticDensity f₁ f₂ (x,y)
      rw [h, zero_mul]
    · have hy : y ∈ (truncationData F).truncationSet T :=
        hT ⟨(x,y), subset_tsupport _ h, rfl⟩
      rw [TruncationData.truncation_apply, ite_eq_left hy, mul_one]
  · intro x hx
    rw [show f₁ x = 0 from Classical.byContradiction fun h => hx (he (subset_tsupport _ h)), zero_mul]

include h₁ h₂ hk₁ hk₂ he₁ he₂ he in
/-- The kernel is eventually constant on every regular region. -/
theorem eventually_truncatedKernel_eq_ellipticTerm (δ : ℝ) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    ∀ᶠ T : lattice F in regionFilter (lattice F) root δ,
      truncatedKernel ν ν (truncationData F) f₁ f₂ T = ellipticTerm F dg f₁ f₂ := by
  have hn : Tendsto (fun T : lattice F => ‖(T : ℝ)‖) (regionFilter (lattice F) root δ) atTop :=
    tendsto_comap.mono_left inf_le_left
  filter_upwards [hn.eventually (eventually_subset_truncationSet
    (isCompact_conjugatingSupport hk₁ hk₂ he))] with T hT
  apply truncatedKernel_eq_ellipticTerm dg h₁ h₂ hk₁ he₁ he₂ he
  intro y hy
  simpa only [mem_truncationSet_iff_radius, Real.norm_eq_abs, abs_abs] using hT hy

include h₁ h₂ hk₁ hk₂ he₁ he₂ he in
theorem hasConstantTerm_of_elliptic_support (δ : ℝ) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => truncatedKernel ν ν (truncationData F) f₁ f₂ T) (ellipticTerm F dg f₁ f₂) := by
  refine ⟨affineWeight _ 0 (ellipticTerm F dg f₁ f₂), tendsto_const_nhds.congr' ?_,
    affineWeight_constantTerm ..⟩
  filter_upwards [eventually_truncatedKernel_eq_ellipticTerm dg h₁ h₂ hk₁ hk₂ he₁ he₂ he δ] with T hT
  simp only [hT, affineWeight_eval, zero_mul, zero_add, sub_self]

variable (dt : Measure (diagonal F)) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

omit [IsUltrametricDist F] [BorelSpace G] in
include he in
theorem split_terms_eq_zero (μa : Measure ℝ) (γ : diagonal F) :
    orbitalProduct F dq f₁ f₂ γ = 0 ∧ weightedOrbital F dq f₁ f₂ γ = 0 ∧
      volumeOrbital F μa dq f₁ f₂ γ = 0 := by
  simp [orbitalProduct, weightedOrbital, volumeOrbital, eq_zero_on_split he]

include h₁ h₂ hk₁ hk₂ he₁ he₂ he in
/-- Both geometric expressions reduce to the elliptic integral under elliptic support.
Uniqueness is used only to evaluate the selected constant term. -/
theorem geometric_of_elliptic_support (μa : Measure ℝ) {δ : ℝ}
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root δ)) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ =
      geometricSide F dg dt dq f₁ f₂ ∧
    volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F μa dg dt dq f₁ f₂ ∧
    volumeDistribution F dg dt dq δ f₁ f₂ = ellipticTerm F dg f₁ f₂ := by
  intro ν
  have h := localDistribution_eq_of_hasConstantTerm ν ν (truncationData F) (lattice F) root δ f₁ f₂
    hU (hasConstantTerm_of_elliptic_support dg h₁ h₂ hk₁ hk₂ he₁ he₂ he δ)
  have hs := split_terms_eq_zero (f₂ := f₂) he dq μa
  dsimp only [ν] at h
  simp [geometricSide, volumeDistribution, volumeGeometricSide, ν, h,
    fun γ => (hs γ).1, fun γ => (hs γ).2.1, fun γ => (hs γ).2.2]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
