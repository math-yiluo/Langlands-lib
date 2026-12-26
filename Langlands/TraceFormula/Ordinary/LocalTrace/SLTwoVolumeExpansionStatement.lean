import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoVolumeWeight
import Mathlib.MeasureTheory.Group.Measure

/-! # The geometric expansion of the local trace formula for `SL₂` with the volume weight

Arthur, *A local trace formula* (1991), (12.9) and (12.13), and Arthur, *A stable trace formula
III* (2003), (6.3), for `G = SL₂` over a nonarchimedean local field of characteristic zero, with the
centre `Z = {±1}`, a character `ζ` of it and tests `f₁ × f̄₂` in the Hecke algebra: the
distribution `J(f₁ × f̄₂)`, obtained from the constant term of the truncated kernel by removing the
contribution of the Borel subgroups, equals the term `M = G` minus one half of the integral over
the diagonal torus of the weighted orbital integrals `J_{M₀}(γ, f)` with the volume weight
`v_{M₀}`. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- For `F` a nonarchimedean local field of characteristic zero (a locally compact, nontrivially
normed field with ultrametric absolute value), a Haar measure `dg` on `SL₂(F)`, the Haar measure
`dt` on the diagonal torus `M₀(F)` for which the kernel of `H₀` has volume `1`, the quotient
measure `dq` on `SL₂(F)/M₀(F)`, the generator `ℓ > 0` of the lattice `𝔞_{M₀,F} = ℓ ℤ` and the
measure `ℓ⁻¹ λ` on `𝔞₀ = ℝ` (for which `𝔞₀/𝔞_{M₀,F}` has volume `1`), a character
`ζ : Z → S¹` of the centre `Z = {±1}`, `ζ⁻¹`-equivariant, locally constant, compactly supported
`f₁`, `f₂`, and `0 < δ ≤ 2`: the distribution `J(f₁ × f̄₂)` equals
`∫_{G_ell} f₁(x) ∫_G conj(f₂(y⁻¹ x y)) dy dx - ½ ∫_{M₀(F)} J_{M₀}(γ, f) dγ`. -/
def SLTwoVolumeExpansionStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [CharZero F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
    [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
    (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle)
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (δ ℓ : ℝ),
    dt {t | ‖((t : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖ = 1} = 1 →
    IsWeilQuotient F dg dt dq →
    0 < ℓ → lattice F = AddSubgroup.zmultiples ℓ →
    IsLocallyConstant f₁ → HasCompactSupport f₁ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₁ →
    IsLocallyConstant f₂ → HasCompactSupport f₂ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₂ →
    0 < δ → δ ≤ 2 →
    volumeDistribution F dg dt dq δ f₁ f₂ =
      volumeGeometricSide F (ENNReal.ofReal ℓ⁻¹ • volume) dg dt dq f₁ f₂

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
