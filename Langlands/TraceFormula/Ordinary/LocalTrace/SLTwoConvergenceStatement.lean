import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoVolumeWeight
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-! # Convergence of the terms of the local trace formula for `SL₂`

Arthur, *A local trace formula* (1991), §3 and the proofs of Proposition 6.1 and Theorem 12.2,
for `G = SL₂` over a nonarchimedean local field of characteristic zero, with the centre
`Z = {±1}`, a character `ζ` of it and tests `f₁ × f̄₂` in the Hecke algebra: the integral defining
the truncated kernel `K^T(f)` converges absolutely for every `T`, the integrals over
`(M₀(F)\G(F))²` defining the weighted orbital integrals at regular `γ ∈ M₀(F)` converge absolutely
for the weights `1`, `ṽ_{M₀}` and `v_{M₀}`, and the resulting functions of `γ`, as well as the
integrand of the term `M = G`, are integrable. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory ComplexConjugate

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- For `F` a nonarchimedean local field of characteristic zero, a Haar measure `dg` on `SL₂(F)`,
the Haar measure `dt` on `M₀(F)` for which the kernel of `H₀` has volume `1`, the quotient measure
`dq` on `SL₂(F)/M₀(F)`, the generator `ℓ > 0` of `𝔞_{M₀,F} = ℓ ℤ`, a character `ζ : Z → S¹` of the
centre `Z = {±1}` and `ζ⁻¹`-equivariant, locally constant, compactly supported `f₁`, `f₂`, with `ν`
the image of `dg` on `SL₂(F)/Z`, we assert the following.
* The quotient measure `dq` is σ-finite.
* for every `T`, `x ↦ K(x, x) u(x, T)` is integrable on `SL₂(F)/Z`;
* for every regular `γ ∈ M₀(F)`, the integrands of `orbitalProduct`, `weightedOrbital` and
  `volumeOrbital` (for the measure `ℓ⁻¹ λ` on `𝔞₀`) are integrable on
  `(SL₂(F)/M₀(F))²`;
* `orbitalProduct`, `weightedOrbital` and `volumeOrbital` are integrable functions of
  `γ ∈ M₀(F)`;
* For each regular elliptic `x` the inner integral of `conj(f₂(y⁻¹ x y))` converges absolutely.
  The product of this integral with `f₁(x)` is integrable on the regular elliptic set. -/
def SLTwoConvergenceStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [CharZero F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
    [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
    (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle)
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (ℓ : ℝ),
    dt {t | ‖((t : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖ = 1} = 1 →
    IsWeilQuotient F dg dt dq →
    0 < ℓ → lattice F = AddSubgroup.zmultiples ℓ →
    IsLocallyConstant f₁ → HasCompactSupport f₁ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₁ →
    IsLocallyConstant f₂ → HasCompactSupport f₂ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₂ →
    let ν : Measure (SpecialLinearGroup (Fin 2) F ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :=
      dg.map QuotientGroup.mk
    let μa : Measure ℝ := ENNReal.ofReal ℓ⁻¹ • volume
    SigmaFinite dq ∧
    (∀ T : ℝ, Integrable (fun q => onQuotient
      (fun x => kernel ν f₁ f₂ x x * (truncationData F).truncation T x) q) ν) ∧
    (∀ γ : diagonal F, discriminant F γ ≠ 0 →
      Integrable (fun p : (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) ×
          (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) =>
        f₁ (p.1.out * γ * p.1.out⁻¹) * conj (f₂ (p.2.out * γ * p.2.out⁻¹))) (dq.prod dq) ∧
      Integrable (fun p : (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) ×
          (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) =>
        f₁ (p.1.out * γ * p.1.out⁻¹) * conj (f₂ (p.2.out * γ * p.2.out⁻¹)) *
          constantWeight F p.1.out⁻¹ p.2.out⁻¹) (dq.prod dq) ∧
      Integrable (fun p : (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) ×
          (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) =>
        f₁ (p.1.out * γ * p.1.out⁻¹) * conj (f₂ (p.2.out * γ * p.2.out⁻¹)) *
          (volumeWeight F μa p.1.out⁻¹ p.2.out⁻¹ : ℂ)) (dq.prod dq)) ∧
    Integrable (fun γ => orbitalProduct F dq f₁ f₂ γ) dt ∧
    Integrable (fun γ => weightedOrbital F dq f₁ f₂ γ) dt ∧
    Integrable (fun γ => volumeOrbital F μa dq f₁ f₂ γ) dt ∧
    (∀ x ∈ ellipticSet F, Integrable (fun y => conj (f₂ (y⁻¹ * x * y))) dg) ∧
    IntegrableOn (fun x => f₁ x * ∫ y, conj (f₂ (y⁻¹ * x * y)) ∂dg) (ellipticSet F) dg

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
