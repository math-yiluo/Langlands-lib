import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightModes
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceGrowth
import Langlands.Analysis.LaplaceShiftGrowth

/-! # Translation and uniform step growth of relative height modes -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi
open RepresentationGrowth Langlands.Global.AdelicSiegelFactors

section Steps
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} {d : ℝ}
  {f g : V → ℂ}

private theorem growth_add (hf : HasStepGrowth v d f) (hg : HasStepGrowth v d g) :
    HasStepGrowth v d (f + g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B + C, fun n => ?_⟩
  rw [Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hB n) (hC n))

private theorem growth_smul (hf : HasStepGrowth v d f) (c : ℂ) :
    HasStepGrowth v d (c • f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨‖c‖ * B, fun n => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
end Steps

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
local notation "A" => AdelicGroupPoints F G
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "δ" => fam.relativeSplitCoordinateDensity J
local notation "z" => fam.relativeSplitAdelicPoint J

/-- The square root of the coordinate density contributes a factor at each shift. -/
theorem relative_density_add (b c : X) :
    Real.sqrt (δ (b + c)).toReal = Real.sqrt (δ b).toReal * Real.sqrt (δ c).toReal := by
  simp only [fam.relativeSplitCoordinateDensity_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add,
    Real.sqrt_mul (Real.exp_pos _).le]

/-- Arbitrary base points in the definition of the profile space ensure
stability under every translation. -/
theorem relativeHeightModes.shift {ψ : A → ℂ} (p : X → ℂ) (hp : p ∈ relativeHeightModes fam J ψ)
    (b : X) : (fun c => p (b + c)) ∈ relativeHeightModes fam J ψ := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    have h := (relativeHeightModes fam J ψ).smul_mem (Real.sqrt (δ b).toReal : ℂ)
      (relativeHeightModes.mem fam J ψ (z b * g))
    refine Eq.mpr (congrArg (· ∈ relativeHeightModes fam J ψ) ?_) h
    funext c
    dsimp only [Pi.smul_apply]
    rw [relative_density_add, add_comm b c, fam.relativeSplitAdelicPoint_add, mul_assoc,
      mul_smul, Complex.real_smul, smul_eq_mul]
  | zero => exact Submodule.zero_mem _
  | add p q _ _ hp hq => exact Submodule.add_mem _ hp hq
  | smul c p _ hp => exact Submodule.smul_mem _ c hp

/-- A majorant for the multiplicative growth in a single step. -/
def relativeStepFactor {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (r : ℕ) (b : X) : ℝ :=
  Real.sqrt (δ b).toReal * adelicHeight F G rho (z b) ^ r

variable {N r : ℕ} {rho : MatrixRepresentation G (Fin N)}

private theorem growth_generator (hN : 0 < N) {ψ : A → ℂ} (hψ : HasPolynomialHeightBound rho r ψ)
    (g : A) {v : X} {d : ℝ} (hd : relativeStepFactor fam J rho r v ≤ d) :
    HasStepGrowth v d (fun b => Real.sqrt (δ b).toReal • ψ (z b * g)) := by
  let H := adelicHeight F G rho
  let w (b : X) := Real.sqrt (δ b).toReal * H (z b * g) ^ r
  have hH (x : A) : 0 ≤ H x := zero_le_one.trans (one_le_adelicHeight F G rho hN x)
  have hw (b : X) : 0 ≤ w b := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH _) _)
  have hstep (b : X) : w (v + b) ≤ Real.exp d * w b := by
    refine le_trans (b := relativeStepFactor fam J rho r v * w b) ?_
      (mul_le_mul_of_nonneg_right (hd.trans (by linarith [Real.add_one_le_exp d])) (hw b))
    unfold w relativeStepFactor
    rw [relative_density_add, fam.relativeSplitAdelicPoint_add, mul_assoc (z v),
      mul_mul_mul_comm (Real.sqrt (δ v).toReal) (_ ^ r), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH _) (adelicHeight_mul_le F G rho hN _ _) _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb (n : ℕ) : w ((n : ℝ) • v) ≤ w 0 * Real.exp (d * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, add_comm _ v]
      refine (hstep _).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos d).le).trans_eq ?_)
      rw [mul_left_comm, ← Real.exp_add, mul_add, mul_one, add_comm d]
  obtain ⟨C, hC, hψ⟩ := hψ
  refine ⟨C * w 0, fun n => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hψ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb n) hC

theorem relativeHeightModes.growth (hN : 0 < N) {ψ : A → ℂ} (hψ : HasPolynomialHeightBound rho r ψ)
    {v : X} {d : ℝ} (hd : relativeStepFactor fam J rho r v ≤ d)
    (p : X → ℂ) (hp : p ∈ relativeHeightModes fam J ψ) : HasStepGrowth v d p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    exact growth_generator fam J hN hψ g hd
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq => exact growth_add hp hq
  | smul c p _ hp => exact growth_smul hp c

/-- One growth rate in each direction for all represented eigenrows. The same
rate works with both signs, at every level and every spectral parameter. -/
theorem exists_relative_growth (𝓓 : InductionData F G) :
    ∃ a : X → ℝ, ∀ {n : ℕ} {Y : Fin n → smoothModel F 𝓓.d}
      {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : Lp ℂ 2 (canonicalMeasure F G)}
      {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}, RepresentsEigenrow 𝓓 Y U x s f →
      ∀ p ∈ relativeHeightModes fam J (fam.constantTerm J (evaluate F G f.val)), ∀ v,
        HasStepGrowth v (a v) p ∧ HasStepGrowth (-v) (a v) p := by
  obtain ⟨N, rho, hN, hrho, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup
    𝓓.rho 𝓓.hrho 𝓓.hsmooth 𝓓.hcalc
  obtain ⟨m, hm⟩ := exists_eigenrow_heightBound 𝓓 hN hrho
  let B := relativeStepFactor fam J rho m
  refine ⟨fun v => max (B v) (B (-v)), ?_⟩
  intro n Y U x s f hf p hp v
  have hct := (hm hf).constantTerm fam hN J
    (fun a ha => hf.1.1 a (rationalImage_le_rationalSubgroup _ ha))
  exact ⟨relativeHeightModes.growth fam J hN hct (le_max_left _ _) p hp,
    relativeHeightModes.growth fam J hN hct (le_max_right _ _) p hp⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
