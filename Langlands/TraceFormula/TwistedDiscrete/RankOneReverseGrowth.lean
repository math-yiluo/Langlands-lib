import Langlands.TraceFormula.TwistedDiscrete.RankOneForwardIntegral
import Langlands.TraceFormula.TwistedDiscrete.EigenrowHeightGrowth

/-! # A common exponential weight on reverse rank-one rays -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open RepresentationGrowth

private theorem exp_bound_of_unit_step {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ t, 0 ≤ w t)
    {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ t, w (t + 1) ≤ B * w t) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → w t ≤ C * Real.exp (B * t) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image hc).bddAbove
  have hC' : 0 ≤ C := (hw 0).trans (hC ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hsmall (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : w t ≤ C * Real.exp (B * t) :=
    (hC ⟨t, ⟨ht, ht'⟩, rfl⟩).trans (le_mul_of_one_le_right hC' (Real.one_le_exp (mul_nonneg hB ht)))
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  induction n generalizing t with
  | zero => exact hsmall t ht (by simpa using hn.trans (by simp : ((0 : ℕ) : ℝ) ≤ 1))
  | succ n ih =>
    by_cases ht' : t ≤ 1
    · exact hsmall t ht ht'
    have h := ih (t - 1) (by linarith) (by push_cast at hn; linarith)
    calc
      w t = w (t - 1 + 1) := by rw [sub_add_cancel]
      _ ≤ B * w (t - 1) := hstep _
      _ ≤ Real.exp B * (C * Real.exp (B * (t - 1))) :=
        mul_le_mul (by linarith [Real.add_one_le_exp B]) h (hw _) (Real.exp_pos _).le
      _ = C * Real.exp (B * t) := by
        rw [mul_left_comm, ← Real.exp_add, show B + B * (t - 1) = B * t by ring]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
local notation "A" => AdelicGroupPoints F G
local notation "ct" => constantTerm F i ν ∅
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "J" => (𝓕).bot
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv J
local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "δ" => rankOneDensity hG hi hν
open Langlands.Global.PositiveRealTorus
set_option quotPrecheck false in
local notation "a₀" => fun s : ℝ => (𝓕).relativeSplitPoint J ((eB).symm (fun _ => s))

theorem rankOneBoundaryPoint_add (s t : ℝ) (y : Y) :
    z (s + t) y = (a₀) s * z t y := by
  let e := ((𝓕).relativeCorootHaar J).choose
  have he (x : B → ℝ) : (eB).symm x = e.symm (Multiplicative.ofAdd x) := rfl
  have h : (fun _ : B => s + t) = (fun _ => s) + (fun _ => t) := rfl
  unfold rankOneBoundaryPoint StandardParabolicFamily.relativeSplitPoint
  simp only [h, he, ofAdd_add, map_mul, Subgroup.coe_mul, mul_assoc]

theorem rankOneDensity_add (s t : ℝ) : δ (s + t) = δ s * δ t := by
  simp only [rankOneDensity, (𝓕).relativeSplitCoordinateDensity_eq,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [add_mul, Finset.sum_add_distrib, Real.exp_add]

/-- The factor for one reverse step of length `b` in a degree `r` height
majorant including the square root of the split density. -/
def rankOneGrowthFactor {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (r : ℕ) (b : ℝ) : ℝ :=
  Real.sqrt (δ (-b)) * adelicHeight F G rho ((a₀) (-b)) ^ r

/-- Polynomial growth on the adelic group gives an exponential bound on the
reverse ray. The exponent is independent of the intercept and boundary point. -/
theorem reverse_bound_rankOneSplitProfile {N : ℕ} {rho : MatrixRepresentation G (Fin N)}
    (hN : 0 < N) {r : ℕ} {f : A → ℂ} (hf : HasPolynomialHeightBound rho r (ct f))
    (a b : ℝ) (y : Y) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖rankOneSplitProfile hG hi hν f y (a + b * (-t))‖ ≤
        C * Real.exp (rankOneGrowthFactor hG hi hν rho r b * t) := by
  let H := adelicHeight F G rho
  let q (t : ℝ) := a + b * (-t)
  let w (t : ℝ) := Real.sqrt (δ (q t)) * H (z (q t) y) ^ r
  have hH (g : A) : 0 ≤ H g := zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  have hq : Continuous q := by unfold q; fun_prop
  have hc : Continuous w :=
    ((continuous_rankOneDensity hG hi hν).comp hq).sqrt.mul
      (((continuous_adelicHeight F G rho hN).comp
        ((continuous_rankOneBoundaryPoint hG hi hν y).comp hq)).pow r)
  have hw (t : ℝ) : 0 ≤ w t := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH _) _)
  have hB : 0 ≤ rankOneGrowthFactor hG hi hν rho r b :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH _) _)
  have hstep (t : ℝ) : w (t + 1) ≤ rankOneGrowthFactor hG hi hν rho r b * w t := by
    have hs : q (t + 1) = -b + q t := by unfold q; ring
    unfold w rankOneGrowthFactor
    rw [hs, rankOneDensity_add, rankOneBoundaryPoint_add, Real.sqrt_mul (show 0 ≤ δ (-b) from ENNReal.toReal_nonneg),
      mul_mul_mul_comm (Real.sqrt (δ (-b))) (adelicHeight F G rho _ ^ r), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH _) (adelicHeight_mul_le F G rho hN _ _) _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨C, hC⟩ := exp_bound_of_unit_step hc hw hB hstep
  obtain ⟨L, hL, hl⟩ := hf
  refine ⟨L * C, fun t ht => ?_⟩
  rw [rankOneSplitProfile, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc L]
  refine le_trans (mul_le_mul_of_nonneg_left (hl _) (Real.sqrt_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC t ht) hL

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open Langlands.Stabilization.Spectral
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Analysis
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
variable
  (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight 𝓓.hG hi ν D Δ

/-- Both ray estimates for the normalized constant term, with a single weight
for all eigenrows and all intercepts in the given positive direction. -/
theorem exists_eigenrow_radialL2Bound {α : characterLattice T} (hr : Δ = {α})
    {v : V T} (hv : ∀ β ∈ Δ, 0 < eval T β v) :
    ∃ d₀ : ℝ, ∀ (T₀ : V T) {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
      {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : E} {s : ℝ} {f : S},
      RepresentsEigenrow 𝓓 X U x s f →
      ∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
        HasRadialL2Bound d₀ (rankOneBoundaryProfile (𝓓 := 𝓓) (hi := hi) (hν := hν)
          D α T₀ v (evaluate F G f.val) y) := by
  obtain ⟨N, rho, hN, hrho, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup
    𝓓.rho 𝓓.hrho 𝓓.hsmooth 𝓓.hcalc
  obtain ⟨r, h⟩ := exists_eigenrow_constantTerm_heightBound 𝓓 hN hrho hi hν
  let B := rankOneGrowthFactor 𝓓.hG hi hν rho r (ω α v)
  refine ⟨B + 1, ?_⟩
  intro T₀ n X U x s f hf
  have hc := (hf.constantTerm_automorphic (hi := hi) (hν := hν)).2.1.1
  filter_upwards [hf.memLp_boundaryProfile (hi := hi) (hν := hν) D hK hr T₀ hv] with y hy
  obtain ⟨C, hC⟩ := reverse_bound_rankOneSplitProfile 𝓓.hG hi hν hN (h hf) (ω α T₀) (ω α v) y
  refine HasRadialL2Bound.of_growth ?_ hy (lt_add_one B) hC
  exact (continuous_rankOneSplitProfile 𝓓.hG hi hν hc y).comp
    (show Continuous (fun t : ℝ => ω α T₀ + ω α v * t) by fun_prop)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
