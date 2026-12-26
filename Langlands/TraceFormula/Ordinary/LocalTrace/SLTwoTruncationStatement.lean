import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTruncation
import Mathlib.MeasureTheory.Group.Measure

/-! # Convergence and the constant term of the truncated kernel for `SL₂`

Arthur, *A local trace formula* (1991): the convergence of the kernel (2.1) and of the
truncated kernel (3.3), and the asymptotic formula of Proposition 4.5 with the exponential
polynomial of (6.5) and Proposition 6.1, for `G = SL₂` over a nonarchimedean local field of
characteristic zero, with the centre `Z = {±1}`, a character `ζ` of it and tests
`f₁ × f̄₂` in the Hecke algebra. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory ComplexConjugate

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- For `F` a nonarchimedean local field of characteristic zero (a locally compact, nontrivially
normed field with ultrametric absolute value), a Haar measure `dg` on `SL₂(F)`, the centre
`Z = {±1}` with the image `ν` of `dg` on `SL₂(F)/Z`, a character `ζ : Z → S¹`, and
`ζ⁻¹`-equivariant, locally constant, compactly supported `f₁`, `f₂`:

1. the integral `K(x, y) = ∫_{SL₂(F)/Z} f₁(xu) conj(f₂(uy)) du` converges absolutely;
2. for every `T`, the integral `K^T(f) = ∫_{SL₂(F)/Z} K(x, x) u(x, T) dx` converges absolutely;
3. for every `δ > 0`, `T ↦ K^T(f)` on the lattice `𝔞_{M₀,F}` is asymptotic, as `T → ∞` with
   `δ |T| ≤ α(T)`, to an exponential polynomial with characters of finite order.
   This is the existence clause for the preliminary constant term `J̃` when `0 < δ ≤ 2`.
   For `δ > 2` the limit condition is vacuous. -/
def SLTwoLocalTruncationStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [CharZero F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
    [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
    (ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle)
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ),
    IsLocallyConstant f₁ → HasCompactSupport f₁ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₁ →
    IsLocallyConstant f₂ → HasCompactSupport f₂ →
      IsEquivariant (Subgroup.center (SpecialLinearGroup (Fin 2) F)) ζ f₂ →
    let ν : Measure (SpecialLinearGroup (Fin 2) F ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :=
      dg.map QuotientGroup.mk
    (∀ x y : SpecialLinearGroup (Fin 2) F,
      Integrable (onQuotient fun u => f₁ (x * u) * conj (f₂ (u * y))) ν) ∧
    (∀ T : ℝ, Integrable
      (onQuotient fun x => kernel ν f₁ f₂ x x * (truncationData F).truncation T x) ν) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℂ,
      HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
        (fun T => truncatedKernel ν ν (truncationData F) f₁ f₂ T) c

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
