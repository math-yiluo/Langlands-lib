import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometric
import Mathlib.MeasureTheory.Group.Measure

/-! # The geometric expansion of the local distribution for `SL₂`

Arthur, *A local trace formula* (1991), Propositions 4.5 and 6.1, for `G = SL₂` over a
nonarchimedean local field of characteristic zero, with the centre `Z = {±1}`, a character `ζ`
of it and tests `f₁ × f̄₂` in the Hecke algebra. The selected value `J̃(f₁ × f̄₂)`
of the truncated kernel equals the sum of the term `M = G` and one half of the integral over the
diagonal torus of the weighted orbital integrals `J̃_{M₀}(γ, f)`. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- For `F` a nonarchimedean local field of characteristic zero (a locally compact, nontrivially
normed field with ultrametric absolute value), a Haar measure `dg` on `SL₂(F)`, the Haar measure
`dt` on the diagonal torus `M₀(F)` for which the kernel of `H₀` has volume `1`, the quotient
measure `dq` on `SL₂(F)/M₀(F)`, the centre `Z = {±1}` with the image `ν` of `dg` on `SL₂(F)/Z`, a
character `ζ : Z → S¹`, `ζ⁻¹`-equivariant, locally constant, compactly supported `f₁`, `f₂`, and
`0 < δ ≤ 2`, the preliminary value `J̃(f₁ × f̄₂)` selected by `localDistribution` equals
`∫_{G_ell} f₁(x) ∫_G conj(f₂(y⁻¹ x y)) dy dx + ½ ∫_{M₀(F)} J̃_{M₀}(γ, f) dγ`. -/
def SLTwoGeometricExpansionStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [CharZero F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
    [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
    (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle)
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (δ : ℝ),
    dt {t | ‖((t : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖ = 1} = 1 →
    IsWeilQuotient F dg dt dq →
    IsLocallyConstant f₁ → HasCompactSupport f₁ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₁ →
    IsLocallyConstant f₂ → HasCompactSupport f₂ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₂ →
    0 < δ → δ ≤ 2 →
    let ν : Measure (SpecialLinearGroup (Fin 2) F ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :=
      dg.map QuotientGroup.mk
    localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ =
      geometricSide F dg dt dq f₁ f₂

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
