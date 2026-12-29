import Langlands.TraceFormula.Local.ConstantTerm.Ordinary
import Langlands.Analysis.Local.QuotientProductFactor

/-! # Scalar inducing kernels and descent to a Levi subgroup -/

noncomputable section

open MeasureTheory Set Langlands.QuotientIntegration
open scoped Pointwise CompactlySupported

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open Local.ConstantTerm

namespace InducingKernel

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ))

/-- Uniform support in the Levi and unipotent coordinates, for both compact arguments. -/
theorem support_box :
    ∃ s : Set (M × I.U), IsCompact s ∧ ∀ (m : M) (u : I.U), (m, u) ∉ s →
      ∀ k l : I.K, f (k.val⁻¹ * (I.i m * u.val) * l.val) = 0 := by
  refine ⟨_, I.levi.isCompact_preimage ((I.compact.mul f.hasCompactSupport).mul I.compact), ?_⟩
  intro m u h k l
  by_contra hn
  apply h
  change I.i m * u.val ∈ (I.K : Set G) * tsupport f * (I.K : Set G)
  rw [show I.i m * u.val = k.val * (k.val⁻¹ * (I.i m * u.val) * l.val) * l.val⁻¹ by group]
  exact mul_mem_mul (mul_mem_mul k.property (subset_tsupport f hn)) (I.K.inv_mem l.property)

variable [T2Space G] [T2Space M] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (dm : Measure M) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du] [IsFiniteMeasureOnCompacts dk]

/-- The kernel on the compact group. For normalized scalar induction `w` includes
both the inducing character and the square root of the parabolic modulus. -/
def kernel (w : C(M, ℂ)) : C_c(I.K × I.K, ℂ) :=
  compactIntegralFullFactor (M × I.U) (dm.prod du)
    { toFun := fun (p, k, l) => w p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val)
      continuous_toFun := by fun_prop
      hasCompactSupport' := by
        obtain ⟨s, hs, hz⟩ := support_box I f
        apply HasCompactSupport.intro (hs.prod isCompact_univ)
        rintro ⟨⟨m, u⟩, k, l⟩ hp
        exact mul_eq_zero_of_right _ (hz m u (by simpa using hp) k l) }

/-- The test on the Levi, with continuous density `δ`. -/
def descend (δ : C(M, ℂ)) : C_c(M, ℂ) :=
  compactIntegralFullFactor (I.U × I.K) (du.prod dk)
    { toFun := fun ((u, k), m) => δ m * f (k.val⁻¹ * (I.i m * u.val) * k.val)
      continuous_toFun := by fun_prop
      hasCompactSupport' := by
        obtain ⟨s, hs, hz⟩ := support_box I f
        apply HasCompactSupport.intro (((hs.image continuous_snd).prod isCompact_univ).prod
          (hs.image continuous_fst))
        rintro ⟨⟨u, k⟩, m⟩ hp
        apply mul_eq_zero_of_right
        exact hz m u (fun h => hp ⟨⟨⟨(m,u), h, rfl⟩, mem_univ _⟩, ⟨(m,u), h, rfl⟩⟩) k k }

omit [T2Space G] [MeasurableSpace M] [BorelSpace M] in
theorem descend_apply (δ : C(M, ℂ)) (m : M) :
    descend I f du dk δ m = δ m * ∫ p : I.U × I.K,
      f (p.2.val⁻¹ * (I.i m * p.1.val) * p.2.val) ∂du.prod dk := by
  rw [← integral_const_mul]
  rfl

omit [T2Space G] [IsFiniteMeasureOnCompacts dm] [BorelSpace M] in
theorem descend_eq_constantTerm [LocallyCompactSpace G] [IsTopologicalGroup M]
    (dg : Measure G) (h : I.radicalMeasure dg dm = du.prod dk)
    (δ : C(M, ℂ)) (hδ : ∀ m, δ m = (NNReal.sqrt (I.ordinaryChart.modulus m) : ℂ)) (m : M) :
    descend I f du dk δ m = I.ordinaryChart.constantTerm dg dm 1 f m := by
  rw [descend_apply, hδ, LeviChart.constantTerm]
  congr 1
  change _ = ∫ p : I.U × I.K, (1 : ℂ) *
    f (p.2.val⁻¹ * (I.i m * p.1.val) * p.2.val) ∂I.radicalMeasure dg dm
  simp only [h, one_mul]

variable [SFinite dm] [SFinite du] [SFinite dk]

/-- Integrate the diagonal, retaining both Haar normalizations. -/
theorem diagonal (δ χ : C(M, ℂ)) :
    (∫ k : I.K, kernel I f dm du (δ * χ) (k, k) ∂dk) =
      ∫ m, descend I f du dk δ m * χ m ∂dm := by
  let F : M × I.U × I.K → ℂ := fun (m, u, k) =>
    (δ m * χ m) * f (k.val⁻¹ * (I.i m * u.val) * k.val)
  have hc : Continuous F := by unfold F; fun_prop
  have hs : HasCompactSupport F := by
    obtain ⟨s, hs, hz⟩ := support_box I f
    apply HasCompactSupport.intro ((hs.image continuous_fst).prod
      ((hs.image continuous_snd).prod isCompact_univ))
    rintro ⟨m, u, k⟩ hp
    exact mul_eq_zero_of_right _ (hz m u (fun h =>
      hp ⟨⟨(m,u), h, rfl⟩, ⟨(m,u), h, rfl⟩, mem_univ _⟩) k k)
  have hi := hc.integrable_of_hasCompactSupport hs (μ := dm.prod (du.prod dk))
  have ha := measurePreserving_prodAssoc dm du dk
  refine (integral_prod_symm _ ((ha.integrable_comp hi.aestronglyMeasurable).mpr hi)).symm.trans ?_
  refine (ha.integral_comp' F).trans ((integral_prod F hi).trans ?_)
  apply integral_congr_ae
  filter_upwards with m
  rw [descend_apply, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  dsimp [F]
  ring

end InducingKernel
end Langlands.TraceFormula.Ordinary.OutsideRatios
