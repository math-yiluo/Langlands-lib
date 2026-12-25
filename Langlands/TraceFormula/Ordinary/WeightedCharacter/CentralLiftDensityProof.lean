import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralLiftDensity
import Langlands.Analysis.Local.QuotientPositiveLifting

/-! # Lifting by compact normalization on the quotient -/

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped CompactlySupported Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

private theorem exists_project_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Z : Subgroup G) (hZ : IsClosed (Z : Set G))
    (μZ : Measure Z) [IsHaarMeasure μZ] [μZ.Regular] [IsMulRightInvariant μZ]
    (ζ : Z →* Circle) (f : G → ℂ) (hf : Continuous f) (he : IsEquivariant Z ζ f)
    (hc : HasCompactSupportModulo Z f) :
    ∃ F : C_c(G, ℂ), CentralLift.project μZ ζ F = f := by
  obtain ⟨K, hK, hs⟩ := hc
  let q : G → LeftQuotient Z := Quotient.mk (QuotientGroup.rightRel Z)
  have hq : Continuous q := continuous_quotient_mk'
  obtain ⟨b, _, hb⟩ := realQuotientCompactNormalization Z hZ μZ (q '' K) (hK.image hq)
  let F : C_c(G, ℂ) :=
    { toFun := fun x => (b x : ℂ) * f x
      continuous_toFun := (Complex.continuous_ofReal.comp b.continuous).mul hf
      hasCompactSupport' := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right }
  refine ⟨F, funext fun x => ?_⟩
  have hcancel (z : Z) : F (z.val * x) * (ζ z : ℂ) = (b (z.val * x) : ℂ) * f x := by
    change (b (z.val * x) : ℂ) * f (z.val * x) * (ζ z : ℂ) = _
    rw [he z x, mul_assoc, mul_right_comm (ζ z : ℂ)⁻¹, inv_mul_cancel₀ (Circle.coe_ne_zero _),
      one_mul]
  unfold CentralLift.project
  simp_rw [hcancel]
  rw [integral_mul_const, integral_complex_ofReal]
  by_cases hx : f x = 0
  · rw [hx, mul_zero]
  have hxq : q x ∈ q '' K := by
    obtain ⟨z, hz, y, hy, rfl⟩ := hs (subset_closure (show x ∈ Function.support f from hx))
    refine ⟨y, hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    simpa using (show z ∈ Z from hz)
  rw [hb x hxq, Complex.ofReal_one, one_mul]

theorem centralLiftDensity : CentralLiftDensityStatement.{u} := by
  intro G _ _ _ _ _ _ _ Z hZ μZ _ _ _
  refine ⟨exists_project_eq Z hZ μZ, ?_⟩
  intro _ _ ω Ξ σ hcent hΞc hΞ hσc hσ hΞZ hσZ K₀ hσK hσN
  have hd := NonarchimedeanHecke.denseRange_toCentralSchwartz (ω := ω)
    hcent hΞc hΞ hσc hσ hΞZ hσZ K₀ hσK hσN
  apply Dense.mono _ hd
  rintro _ ⟨f, rfl⟩
  exact exists_project_eq Z hZ μZ ω.toMonoidHom f f.locallyConstant.continuous
    f.isEquivariant (CentralCharacterTestSupport.hasCompactSupportModulo f)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
