import Langlands.TraceFormula.Ordinary.OrbitIntegral

/-! # Absolute integration from almost everywhere comparisons on branches -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical ENNReal

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

universe w

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {M N : S.Levi}

namespace GlobalLabels

/-- A comparison on the branches above one inducing group. It need not
specify values on the exceptional sets of reducible inductions. -/
structure BranchComparison (C : GlobalLabels.{w} P t) (h : M ≤ N) (g : L.Rep N → ℂ)
    (u : C.Spherical M → L.RelativeTwists h → ℂ) : Prop where
  measurable : StronglyMeasurable g
  countable : Countable (C.Spherical M)
  compare : ∀ ρ : P.disc M, (g ∘ P.branch h ρ) =ᵐ[P.axis h]
    fun ξ => ∑' σ : C.Fibre ρ, u σ.val ξ
  term : ∀ σ, Integrable (u σ) (P.axis h)
  absolute : Summable (fun σ => ∫ ξ, ‖u σ ξ‖ ∂P.axis h)

namespace BranchComparison

variable {h : M ≤ N} {g : L.Rep N → ℂ} {u : C.Spherical M → L.RelativeTwists h → ℂ}
  (R : C.BranchComparison h g u)

include R

private theorem absolute_sigma :
    Summable (fun p : Σ ρ : P.disc M, C.Fibre ρ => ∫ ξ, ‖u p.2.val ξ‖ ∂P.axis h) :=
  (C.orbitEquiv M).summable_iff.mpr R.absolute

private theorem fibre (ρ : P.disc M) :
    Integrable (P.inducedValue h g ρ) (P.axis h) ∧
    (∫ ξ, P.inducedValue h g ρ ξ ∂P.axis h) =
      ∑' σ : C.Fibre ρ, ∫ ξ, u σ.val ξ ∂P.axis h ∧
    (∫ ξ, ‖P.inducedValue h g ρ ξ‖ ∂P.axis h) ≤
      ∑' σ : C.Fibre ρ, ∫ ξ, ‖u σ.val ξ‖ ∂P.axis h := by
  have := R.countable
  have hs := R.absolute_sigma.sigma_factor ρ
  have hi (σ : C.Fibre ρ) := R.term σ.val
  have ht := KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs
  have he := (P.inducedValue_ae h g ρ).trans (R.compare ρ)
  refine ⟨ht.congr he.symm, (integral_congr_ae he).trans
    (integral_tsum_of_summable_integral_norm hi hs).symm, ?_⟩
  rw [integral_congr_ae (he.mono (fun _ hξ => congrArg norm hξ))]
  have hp (σ : C.Fibre ρ) : 0 ≤ ∫ ξ, ‖u σ.val ξ‖ ∂P.axis h :=
    integral_nonneg fun _ => norm_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm ht, ENNReal.ofReal_tsum_of_nonneg hp hs]
  calc
    _ ≤ ∫⁻ ξ, ∑' σ : C.Fibre ρ, ‖u σ.val ξ‖ₑ ∂P.axis h :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' σ : C.Fibre ρ, ∫⁻ ξ, ‖u σ.val ξ‖ₑ ∂P.axis h :=
      lintegral_tsum fun σ => (hi σ).aestronglyMeasurable.enorm
    _ = _ := tsum_congr fun σ => (ofReal_integral_norm_eq_lintegral_enorm (hi σ)).symm

private theorem norm_summable :
    Summable (fun ρ => ∫ ξ, ‖P.inducedValue h g ρ ξ‖ ∂P.axis h) :=
  R.absolute_sigma.sigma.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun ρ => (R.fibre ρ).2.2)

theorem integrable : Integrable g (P.induced h) :=
  (P.integrable_induced_iff h R.measurable).mpr ⟨fun ρ => (R.fibre ρ).1, R.norm_summable⟩

theorem hasSum : HasSum (fun σ => ∫ ξ, u σ ξ ∂P.axis h) (∫ π, g π ∂P.induced h) := by
  have hs : Summable (fun σ => ∫ ξ, u σ ξ ∂P.axis h) :=
    R.absolute.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  rw [P.integral_induced h R.integrable, hs.hasSum_iff]
  rw [← (C.orbitEquiv M).tsum_eq (fun σ => ∫ ξ, u σ ξ ∂P.axis h)]
  refine ((C.orbitEquiv M).summable_iff.mpr hs).tsum_sigma.trans ?_
  exact tsum_congr fun ρ => (R.fibre ρ).2.1.symm

theorem integral_norm_le : (∫ π, ‖g π‖ ∂P.induced h) ≤ ∑' σ, ∫ ξ, ‖u σ ξ‖ ∂P.axis h := by
  rw [P.integral_induced h R.integrable.norm,
    ← (C.orbitEquiv M).tsum_eq (fun σ => ∫ ξ, ‖u σ ξ‖ ∂P.axis h)]
  refine le_trans (le_of_eq (tsum_congr ?_))
    ((R.norm_summable.tsum_le_tsum (fun ρ => (R.fibre ρ).2.2) R.absolute_sigma.sigma).trans_eq
      R.absolute_sigma.tsum_sigma.symm)
  intro ρ
  refine integral_congr_ae ?_
  filter_upwards [P.inducedValue_ae h g ρ, P.inducedValue_ae h (fun π => ‖g π‖) ρ]
    with ξ he he'
  rw [he, he']
  rfl

end BranchComparison
end GlobalLabels

namespace OutsideData

variable (D : OutsideData C) (h : M ≤ N) (f : L.Rep N → ℂ)

def branchTerm (σ : C.Spherical M) (ξ : L.RelativeTwists h) : ℂ :=
  D.term h σ ξ * f (P.branch h (C.inside M σ) ξ)

theorem branchComparison (hm : StronglyMeasurable (fun π => spectralCoefficient D N π * f π))
    (hc : Countable (C.Spherical M))
    (hr : ∀ ρ : P.disc M, ∀ᵐ ξ ∂P.axis h, D.Regular h ρ ξ (P.branch h ρ ξ))
    (hi : ∀ σ : C.Spherical M, Integrable (D.branchTerm h f σ) (P.axis h))
    (hs : Summable (fun p => ∫ ξ, ‖D.orbitTerm h f p ξ‖ ∂P.axis h)) :
    C.BranchComparison h (fun π => spectralCoefficient D N π * f π) (D.branchTerm h f) := by
  refine ⟨hm, hc, ?_, hi, ?_⟩
  · intro ρ
    filter_upwards [hr ρ] with ξ hξ
    rw [Function.comp_apply, D.coefficient_regular hξ, weight, ← tsum_mul_right]
    refine tsum_congr fun σ => ?_
    have he := C.inside_orbitEquiv M ⟨ρ, σ⟩
    change C.inside M σ.val = ρ at he
    rw [branchTerm, he]
  · apply (C.orbitEquiv M).summable_iff.mp
    refine hs.congr fun p => ?_
    simp only [Function.comp_apply, branchTerm, GlobalLabels.inside_orbitEquiv]
    rfl

end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
