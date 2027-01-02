import Langlands.TraceFormula.Local.ArthurApproachStatement
import Langlands.Endoscopy.Weighted.PolynomialMass

/-! # Logarithmic integrals with root denominators and a positive mass bound -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Classical

namespace Langlands.TraceFormula.Local

open GMFamily Stabilization.Local.Weighted Endoscopy.Weighted.Unramified
open Endoscopy.Weighted.LogGerm (Torus eval)

universe u w

/-- A polynomial in logarithms of rational vector norms gives an integral
with a power estimate if each norm has a two-sided positive mass bound.
The polynomial vectors may involve the denominators of Arthur's conjugator. -/
def ArthurLogIntegralStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {T ι Ω κ : Type} [Fintype T] [Fintype ι] [Fintype Ω] [Fintype κ]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (χ : a → T → ℤ),
    (∀ α ∈ (restrictedRoots a R).erase 0, χ α ≠ 0) →
    let I := ((restrictedRoots a R).erase 0).image χ
    let c := fun t : Torus F T => fun β : I => (eval β.val t : F)⁻¹
    let l := 𝓝[offRootWalls R a F χ] (1 : Torus F T)
    let d := fun t : Torus F T => ‖splitParameters t - splitParameters (1 : Torus F T)‖
    ∀ (dx : Measure (ι → F)) [dx.IsAddHaarMeasure]
      (P : Ω → κ → MvPolynomial ((T ⊕ T) ⊕ ((↥I ⊕ ↥I) ⊕ ι)) F),
      let W := fun ω t x => ‖fun k => MvPolynomial.eval (Sum.elim (splitParameters t)
        (Sum.elim (Sum.elim (c t) (fun β => (1 - c t β)⁻¹)) x)) (P ω k)‖
      ∀ (K : Set (ι → F)), IsCompact K → (∀ ω, PositiveMass l dx K (W ω)) →
      ∃ D : ℕ, ∀ (φ : (ι → F) → ℂ), Measurable φ → HasCompactSupport φ →
        (∃ b : ℝ, ∀ x, ‖φ x‖ ≤ b) → ∀ p : MvPolynomial Ω ℂ,
        let f := fun t x => φ x * MvPolynomial.eval (fun ω => (Real.log (W ω t x) : ℂ)) p
        (∀ᶠ t in l, Integrable (f t) dx) ∧
        ∃ g ∈ Submodule.span ℂ (chartFunctions d D),
          (fun t => ∫ x, f t x ∂dx) =ᶠ[l] g ∧ Tendsto (fun t => ∫ x, f t x ∂dx) l (𝓝 (g 1)) ∧
          ∃ B e : ℝ, 0 < B ∧ 0 < e ∧ ∀ᶠ t in l, ‖(∫ x, f t x ∂dx) - g 1‖ ≤ B * d t ^ e

end Langlands.TraceFormula.Local
