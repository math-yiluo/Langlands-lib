import Langlands.TraceFormula.Ordinary.OutsideClassSum
import Langlands.TraceFormula.Ordinary.OutsideHecke

/-! # Growth of partial Hecke L-functions -/

noncomputable section
set_option autoImplicit false
open Classical
open scoped Real
open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.FunctionalEquationComparison.RelativeWeilEngine
open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Hecke

section Archimedean
variable {K : Type*} [Field K] [NumberField K]
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ) (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)
  (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
  (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)

/-- The nonvanishing multiplier left by the Gaussian integrals and the torsion units
after multiplication by the reciprocal archimedean L-factors. -/
def zetaMultiplier (s : ℂ) : ℂ :=
  (NumberField.Units.torsionOrder K : ℂ) * archimedeanZetaRatio aR aC dR dC s

theorem zetaMultiplier_ne (s : ℂ) : zetaMultiplier aR aC dR dC s ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos K).ne')
    (archimedeanZetaRatio_ne_zero aR aC dR dC s)

private theorem power_order {c : ℂ} (hc : c ≠ 0) (u v d : ℂ) :
    EntireOfFiniteOrder (fun s : ℂ => c ^ (-(s + u + v) / d)) := by
  have he : (fun s : ℂ => c ^ (-(s + u + v) / d)) =
      fun s => c ^ (-(u + v) / d + (-1 / d) * s) := by
    funext s
    congr 1
    ring
  rw [he]
  exact EntireOfFiniteOrder.cpow_affine hc _ _

theorem zetaMultiplier_order : EntireOfFiniteOrder (zetaMultiplier aR aC dR dC) := by
  unfold zetaMultiplier archimedeanZetaRatio
  refine (EntireOfFiniteOrder.const _).mul (EntireOfFiniteOrder.mul ?_ ?_)
  · refine EntireOfFiniteOrder.prod Finset.univ (fun v s =>
      ((|(aR v : ℝ)| : ℝ) : ℂ) ^ (-(s + (dR v).exponent + (((dR v).parity : ℕ) : ℂ)) / 2))
      (fun v _ => power_order ?_ _ _ _)
    exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (aR v).ne_zero)
  · refine EntireOfFiniteOrder.prod Finset.univ (fun v s =>
      (π / 2 : ℂ) * (‖(aC v : ℂ)‖ : ℂ) ^
        (-(s + (dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2))) fun v _ => ?_
    refine (EntireOfFiniteOrder.const _).mul ?_
    simpa only [div_one] using power_order
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (aC v).ne_zero))
      (dC v).exponent ((dC v).weight.natAbs / 2) 1

theorem infiniteDenominator_order : EntireOfFiniteOrder (heckeInfiniteDenominator dR dC) :=
  (EntireOfFiniteOrder.prod Finset.univ (fun v => (dR v).lFactor.denominator)
    (fun v _ => EntireOfFiniteOrder.realCharacter (dR v))).mul
  (EntireOfFiniteOrder.prod Finset.univ (fun v => (dC v).lFactor.denominator)
    (fun v _ => EntireOfFiniteOrder.complexCharacter (dC v)))

theorem finiteMellin_order (χ : HeckeCharacter K) :
    ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q s ≠ 0 ∧ P s = finiteMellin χ s * Q s ∧
        HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) s) (finiteMellin χ s) := by
  let ψ := standardGlobalAdditiveCharacter K
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  obtain ⟨hf, hr, hc⟩ := localData χ ψ hψ
  choose ψf hψf hμ using hf
  choose aR haR using fun v : {v : InfinitePlace K // v.IsReal} => (hr v.1 v.2).1
  choose dR hdR using fun v : {v : InfinitePlace K // v.IsReal} => (hr v.1 v.2).2
  choose aC haC using fun v : {v : InfinitePlace K // v.IsComplex} => (hc v.1 v.2).1
  choose dC hdC using fun v : {v : InfinitePlace K // v.IsComplex} => (hc v.1 v.2).2
  obtain ⟨P, Q, hP, hQ, σ, he⟩ := Theta.classSum_order aR aC dR dC χ ψ hψ ψf hψf
    (fun v => Classical.choice (hμ v)) haR haC hdR hdC
  refine ⟨_, _, hP.mul (infiniteDenominator_order dR dC),
    (zetaMultiplier_order aR aC dR dC).mul hQ, σ, fun s hs => ?_⟩
  obtain ⟨hne, hval, hp, hR, hC⟩ := he s hs
  refine ⟨mul_ne_zero (zetaMultiplier_ne _ _ _ _ _) hne, ?_, hp⟩
  have hZ : Theta.zetaIntegral aR aC dR dC s * heckeInfiniteDenominator dR dC s =
      archimedeanZetaRatio aR aC dR dC s := integral_mul_infiniteDenominator aR aC dR dC s hR hC
  rw [hval, zetaMultiplier, ← hZ]
  ring

end Archimedean

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)

theorem hasContinuation : HasContinuation (value χ ∅) := by
  obtain ⟨P, Q, hP, hQ, σ, he⟩ := finiteMellin_order χ
  obtain ⟨τ, hτ⟩ := hasEulerProduct χ 1 one_ne_zero ∅
  refine ⟨P, Q, hP, hQ, ⟨((σ + 1 : ℝ) : ℂ), (he _ (by simp)).1⟩, max σ τ, fun s hs => ?_⟩
  obtain ⟨hsσ, hsτ⟩ := max_lt_iff.mp hs
  obtain ⟨_, hval, hp⟩ := he s hsσ
  have hv : HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) s)
      (value χ ∅ s) := by
    simpa [factor_zero] using (hτ s hsτ).1
  rw [hval, hp.unique hv]

/-- Finite order for any finite set of omitted finite places and nonzero twist scale. -/
theorem finiteOrder (k : ℝ) (hk : k ≠ 0) (V : Finset (FinitePlace K)) :
    (partialL χ k hk V).FiniteOrder := by
  rw [finiteOrder_iff]
  obtain ⟨L, _, hprod, horder⟩ :=
    (hasContinuation χ).partialL (hasEulerProduct χ k hk ∅) k hk
  exact horder.congr (hprod.germ (product χ k hk ∅) L.mero (partialL χ k hk ∅).mero)

end Langlands.TraceFormula.Ordinary.OutsideRatios.Hecke
