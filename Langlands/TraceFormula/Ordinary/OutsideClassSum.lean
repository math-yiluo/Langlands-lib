import Langlands.TraceFormula.Ordinary.OutsideClearing
import Langlands.Global.Hecke.HeckeClassMellin

/-! # Finite order of the ideal class expansion for a Hecke character -/

noncomputable section
set_option autoImplicit false
open MeasureTheory NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped nonZeroDivisors Classical
open Langlands.Global hiding FinitePlace InfinitePlace
open Langlands.Global.HeckeDivisor Langlands.Global.HeckeTheta
open Langlands.Global.HeckeDivisorEulerProduct
open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open Langlands.Global.CompletionPadic Langlands.ClassFieldTheory.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.Global.Hecke Langlands.HarmonicAnalysis
open Langlands.Global.HeckeAssembly

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Theta

variable {K : Type*} [Field K] [NumberField K]
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ) (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)
  (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
  (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
  (χ : HeckeCharacter K)

private theorem exp_zpow (c b : ℂ) (m : ℤ) :
    EntireOfFiniteOrder (fun s : ℂ => (c * Complex.exp (-s * b)) ^ m) := by
  have he : (fun s : ℂ => (c * Complex.exp (-s * b)) ^ m) =
      fun s => c ^ m * Complex.exp (0 + (-(m : ℂ) * b) * s) := by
    funext s
    rw [mul_zpow, ← Complex.exp_int_mul]
    congr 2
    ring
  rw [he]
  exact (EntireOfFiniteOrder.const _).mul (EntireOfFiniteOrder.exponential.affine _ _)

theorem classFactor_order (d : FinitePlaceDivisor K) : EntireOfFiniteOrder (classFactor χ d) := by
  unfold classFactor
  exact EntireOfFiniteOrder.prod d.support (fun v s =>
    ((χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) *
      spectralVariable (topologicalData v) s) ^ d v) fun v _ => exp_zpow _ _ _

private theorem shift_bound {ι : Type*} [Finite ι] (e : ι → ℂ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ i, 0 < (s + e i).re := by
  obtain ⟨σ, hσ⟩ := (Set.finite_range fun i => -(e i).re).bddAbove
  exact ⟨σ, fun s hs i => by
    rw [Complex.add_re]
    exact neg_lt_iff_pos_add.mp (lt_of_le_of_lt (hσ (Set.mem_range_self i)) hs)⟩

/-- The archimedean integral that multiplies the finite Mellin series upon unfolding. -/
def zetaIntegral (s : ℂ) : ℂ :=
  ∫ y, gaussF aR aC dR dC y * mixedChar dR dC y * (mixedEmbedding.norm y : ℂ) ^ (s - 1)

variable (ψ : UnitaryAdditiveCharacter (Adeles K))
  (hdiag : ∀ x : K, ψ (diagonal K x) = 1)
  (ψf : ∀ v : Global.FinitePlace K,
    @UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _ (topologicalData v).topology)
  (hf : ∀ v, IsFiniteAdditiveComponent ψ v (ψf v))
  (μ : ∀ v : Global.FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (hR : ∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v))
  (hC : ∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v))

include hdiag hf hR hC μ in
private theorem theta_tails (d : FinitePlaceDivisor K)
    (T : (fundamentalDyadicCone (K := K)).ThetaData volume)
    (hχ : T.χ = mixedChar dR dC)
    (hF : ∀ x, T.f x = thetaSeries (thetaCoeff χ d) (gaussF aR aC dR dC) x -
      thetaCoeff χ d 0 * gaussF aR aC dR dC 0)
    (hG : ∀ x, T.g x = thetaSeries (fourierThetaCoeff χ ψf μ d) (gaussG aR aC dR dC) x⁻¹ -
      fourierThetaCoeff χ ψf μ d 0 * gaussG aR aC dR dC 0) :
    EntireOfFiniteOrder T.E1 ∧ EntireOfFiniteOrder T.E2 := by
  obtain ⟨A, τ, hA⟩ := exists_norm_mixedCharFun_le_cone (fun v => (dR v).parity)
    (fun v => (dR v).exponent) (fun v => (dC v).weight) (fun v => (dC v).exponent)
  have hχ' : ∀ x ∈ fundamentalCone K, ‖T.χ x‖ ≤ A * mixedEmbedding.norm x ^ τ := by
    rw [hχ]
    exact hA
  constructor
  · obtain ⟨_, _, hc, hb⟩ := exists_gaussF_le aR aC dR dC
    obtain ⟨_, _, _, _, hD, hc', hdec⟩ := exists_thetaSeries_decay_cone (latticeIdeal d)
      (mem_latticeIdeal_of_thetaCoeff_ne_zero χ d) (norm_thetaCoeff_le_one χ d) hc hb
    refine EntireOfFiniteOrder.upper T (GaussianMoment.upper T hχ' hD hc' ?_)
    intro x hx hN
    rw [hF x]
    exact (hdec x hx hN).2
  · let n := additiveConductorDivisor ψ hdiag ψf hf aR hR aC hC
    have hn : ∀ v ∉ n.support, (topologicalData v).additiveConductor (ψf v) = 0 :=
      fun v hv => show n v = 0 from Finsupp.notMem_support_iff.mp hv
    obtain ⟨e, _, he⟩ := exists_fourierThetaCoeff_support χ ψf μ n.support hn d
    obtain ⟨_, hM⟩ := exists_norm_fourierThetaCoeff_le χ ψf μ n.support hn d
    obtain ⟨_, _, hc, hb⟩ := exists_gaussG_le aR aC dR dC
    obtain ⟨_, _, _, _, hD, hc', hdec⟩ := exists_thetaSeries_inv_decay_cone (latticeIdeal e)
      he hM hc hb
    refine EntireOfFiniteOrder.lower T (GaussianMoment.lower T hχ' hD hc' ?_)
    intro x hx hN
    rw [hG x]
    exact (hdec x hx hN).2

include hdiag hf hR hC μ in
theorem classSum_order
    (hdR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (hdC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) :
    ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q s ≠ 0 ∧
        P s = (Units.torsionOrder K : ℂ) * zetaIntegral aR aC dR dC s * finiteMellin χ s * Q s ∧
        HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) s) (finiteMellin χ s) ∧
        (∀ v, 0 < (s + (dR v).exponent + (((dR v).parity : ℕ) : ℂ)).re) ∧
        (∀ v, 0 < (s + (dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2).re) := by
  choose T hTχ hTl hTf hTg using fun C : ClassGroup (𝓞 K) =>
    exists_thetaData aR aC dR dC χ ψ hdiag ψf hf μ hR hC (classRepresentative C)
  have ht := fun C => theta_tails aR aC dR dC χ ψ hdiag ψf hf μ hR hC
    (classRepresentative C) (T C) (hTχ C) (hTf C) (hTg C)
  obtain ⟨P, Q, hP, hQ, σ, he⟩ := sum_cleared T 1 (fun C => (hTl C).trans (hTl 1).symm)
    (fun C => (ht C).1) (fun C => (ht C).2) (fun C => classFactor χ (classRepresentative C))
    (fun C => classFactor_order χ _)
  obtain ⟨σM, hM⟩ := (T 1).exists_re_gt
  obtain ⟨σf, _, _, _, hfin⟩ := exists_finiteMellin_common_halfPlane χ ψ hdiag ψf hf μ aR hR aC hC
  obtain ⟨σR, hr⟩ := shift_bound fun v => (dR v).exponent + (((dR v).parity : ℕ) : ℂ)
  obtain ⟨σC, hc⟩ := shift_bound fun v => (dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2
  refine ⟨P, Q, hP, hQ, max σ (max σM (max σf (max σR σC))), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨hσ, hsM, hsf, hsR, hsC⟩ := hs
  obtain ⟨hcoef, _, _, hprod, _⟩ := hfin s hsf
  obtain ⟨hne, hval⟩ := he s hσ
  refine ⟨hne, ?_, hprod, ?_, ?_⟩
  · have hratio : ∀ C, 1 < ‖(T C).ratio (s - 1)‖ := by
      intro C
      have heq : (T C).ratio (s - 1) = (T 1).ratio (s - 1) := by
        rw [DyadicCone.ThetaData.ratio, DyadicCone.ThetaData.ratio, hTl, hTl]
      exact heq.symm ▸ (hM s hsM).1
    have hint := integrable_mixedGaussian_mul_mixedCharFun (fun v => (aR v : ℝ))
      (fun v => ((aC v : ℂˣ) : ℂ)) (fun v => (dR v).parity) (fun v => (dR v).exponent)
      (fun v => (dC v).weight) (fun v => (dC v).exponent) (fun v => (aR v).ne_zero)
      (fun v => (aC v).ne_zero) s (by simpa only [add_assoc] using hr s hsR)
      (by simpa only [add_assoc] using hc s hsC)
    rw [hval, sum_classFactor_mul_M aR aC dR dC χ hdR hdC T hTχ hTf s hratio hcoef hint]
    rfl
  · simpa only [add_assoc] using hr s hsR
  · simpa only [add_assoc] using hc s hsC

end Langlands.TraceFormula.Ordinary.OutsideRatios.Theta
