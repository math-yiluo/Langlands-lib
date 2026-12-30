import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceForward
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceLevel
import Langlands.TraceFormula.TwistedDiscrete.EigenrowHeightGrowth
import Langlands.TraceFormula.GeometricKernel.FixedShift

/-! # Common backward growth and two ray estimates for maximal faces -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open RepresentationGrowth

private theorem continuous_fixed_slice {Ω E : Type} [TopologicalSpace Ω] [TopologicalSpace E]
    {u : ℝ × Ω → E} (hu : Continuous u) (y : Ω) :
    Continuous fun t => u (t, y) :=
  hu.comp (show Continuous (fun t : ℝ => (t, y)) from continuous_id.prodMk continuous_const)

private theorem radial_bound_of_slice {Ω : Type} [TopologicalSpace Ω]
    {u : ℝ × Ω → ℂ} (hu : Continuous u) (y : Ω) (a b B : ℝ)
    (hf : MemLp (fun t => u (a + b * t, y)) 2 (volume.restrict (Set.Ici 0)))
    (hr : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖u (a + b * (-t), y)‖ ≤ C * Real.exp (B * t)) :
    HasRadialL2Bound (B + 1) (fun t => u (a + b * t, y)) := by
  obtain ⟨C, hC⟩ := hr
  refine HasRadialL2Bound.of_growth ?_ hf (lt_add_one B) hC
  exact (continuous_fixed_slice hu y).comp (show Continuous (fun t : ℝ => a + b * t) by fun_prop)

private theorem exp_bound_of_step {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ t, 0 ≤ w t)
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

private theorem reverse_bound_profile {H : Type} [Monoid H] [TopologicalSpace H]
    (D : ℝ → ℝ) (z : ℝ → H) (x : H) (h : H → ℝ) (f : H → ℂ) (r : ℕ) (a b : ℝ)
    (hd : Continuous D) (hz : Continuous z) (hc : Continuous h)
    (hd₀ : ∀ t, 0 ≤ D t) (hh : ∀ g, 0 ≤ h g) (hm : ∀ g, h (x * g) ≤ h x * h g)
    (hd' : ∀ t, D (-b + t) = D (-b) * D t) (hz' : ∀ t, z (-b + t) = x * z t)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * h g ^ r) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Real.sqrt (D (a + b * (-t))) • f (z (a + b * (-t)))‖ ≤
      C * Real.exp (Real.sqrt (D (-b)) * h x ^ r * t) := by
  let q (t : ℝ) := a + b * (-t)
  let w (t : ℝ) := Real.sqrt (D (q t)) * h (z (q t)) ^ r
  have hq : Continuous q := by unfold q; fun_prop
  have hwc : Continuous w := ((hd.comp hq).sqrt).mul ((hc.comp (hz.comp hq)).pow r)
  have hw (t : ℝ) : 0 ≤ w t := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hh _) _)
  have hB : 0 ≤ Real.sqrt (D (-b)) * h x ^ r :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hh _) _)
  have hstep (t : ℝ) : w (t + 1) ≤ Real.sqrt (D (-b)) * h x ^ r * w t := by
    have hs : q (t + 1) = -b + q t := by unfold q; ring
    unfold w
    rw [hs, hd', hz', Real.sqrt_mul (hd₀ _),
      mul_mul_mul_comm (Real.sqrt (D (-b))) (h x ^ r), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh _) (hm _) _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨C, hC⟩ := exp_bound_of_step hwc hw hB hstep
  obtain ⟨L, hL, hl⟩ := hf
  refine ⟨L * C, fun t ht => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc L]
  refine le_trans (mul_le_mul_of_nonneg_left (hl _) (Real.sqrt_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC t ht) hL

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (S : ↥(maximalCutoffFaces ν hG hi))
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "J" => maximalFaceIndex hG hi S
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
local notation "z" => maximalBoundaryPoint hG hi hν S (K := K)
local notation "δ" => maximalFaceDensity hG hi hν S
set_option quotPrecheck false in
local notation "a₀" => fun s : ℝ => (𝓕).relativeSplitAdelicPoint J (fun _ => s)
set_option quotPrecheck false in
local notation "ct" => (𝓕).constantTerm J
local notation "P" => maximalFaceProfile hG hi hν S (K := K)

theorem maximalBoundaryPoint_add (s t : ℝ) (y : Y) : z (s + t) y = (a₀) s * z t y := by
  have he : (a₀) (s + t) = (a₀) s * (a₀) t :=
    (𝓕).relativeSplitAdelicPoint_add J (fun _ => s) (fun _ => t)
  unfold maximalBoundaryPoint
  exact (congrArg (fun x : AdelicGroupPoints F G => x * (AdelicGroupPoints.map F M G
    ((𝓕).l J ≫ (𝓕).p J) y.1.val * y.2.val)) he).trans (mul_assoc _ _ _)

theorem maximalFaceDensity_add (s t : ℝ) : δ (s + t) = δ s * δ t := by
  simp only [maximalFaceDensity, (𝓕).relativeSplitCoordinateDensity_eq,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [add_mul, Finset.sum_add_distrib, Real.exp_add]

/-- Multiplicative bound for one step in the reverse direction for the
square root of the modular density times a power of the matrix height. -/
def maximalFaceGrowthFactor {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (r : ℕ) (b : ℝ) : ℝ :=
  Real.sqrt (δ (-b)) * adelicHeight F G rho ((a₀) (-b)) ^ r

/-- The base, row and boundary point affect the constant but the exponent
only depends on the face, speed, matrix realization and growth degree. -/
theorem reverse_bound_maximalFaceProfile {N : ℕ} {rho : MatrixRepresentation G (Fin N)}
    (hN : 0 < N) {r : ℕ} {f : ContinuousRationalFunctions F G}
    (hf : HasPolynomialHeightBound rho r (ct (evaluate F G f)))
    (a b : ℝ) (y : Y) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖P f y (a + b * (-t))‖ ≤ C * Real.exp (maximalFaceGrowthFactor hG hi hν S rho r b * t) := by
  have hy := continuous_fixed_slice (continuous_maximalBoundaryPoint hG hi hν S (K := K)) y
  exact reverse_bound_profile (δ) (fun t => z t y) ((a₀) (-b)) (adelicHeight F G rho)
    (ct (evaluate F G f)) r a b (continuous_maximalFaceDensity hG hi hν S) hy
    (continuous_adelicHeight F G rho hN) (fun _ => ENNReal.toReal_nonneg)
    (fun g => zero_le_one.trans (one_le_adelicHeight F G rho hN g))
    (adelicHeight_mul_le F G rho hN _) (maximalFaceDensity_add hG hi hν S (-b))
    (fun t => maximalBoundaryPoint_add hG hi hν S (-b) t y) hf

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Analysis Langlands.Stabilization.Spectral
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {𝓓 : ProperLevi.InductionData F G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} (hν : IsGenericCocharacter i ν)
  {D : RelativeRootReflectionData i}
  {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K}
  {hρ : Function.Bijective (restrictToTorus F i ν ∅)}
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "hBot" => isIwasawaCompact_familyBot 𝓓.hG hi hν hK

/-- At each fixed positive speed there is a common exponent for all rows and
all starting heights. The estimates hold outside a null set for each row. -/
theorem HasHighMaximalIntegrals.radial_bounds {I : Type} {f : I → FinitePlotSmoothRationalFunctions F G}
    (hint : HasHighMaximalIntegrals (𝓓 := 𝓓) (hi := hi) D hK hρ f)
    {n : ℕ} {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {e : I → Lp ℂ 2 (canonicalMeasure F G)} {s : I → ℝ}
    (hf : ∀ j, RepresentsEigenrow 𝓓 X U (e j) (s j) (f j))
    (S : ↥(maximalCutoffFaces ν 𝓓.hG hi)) {w : ℝ} (hw : 0 < w) :
    ∃ d : ℝ, ∀ j, ∀ᵐ y ∂((𝓕).leviCompactMeasure (maximalFaceIndex 𝓓.hG hi S) hBot),
      ∀ a : ℝ, HasRadialL2Bound d (fun t =>
        maximalFaceProfile 𝓓.hG hi hν S (K := 𝓓.K) (f j).val y (a + w * t)) := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨Tp, _, hT, -⟩ := exists_high_positive_ray (i := i) (ν := ν) c
  obtain ⟨N, rho, hN, hrho, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup
    𝓓.rho 𝓓.hrho 𝓓.hsmooth 𝓓.hcalc
  obtain ⟨r, hr⟩ := exists_eigenrow_heightBound 𝓓 hN hrho
  let B := maximalFaceGrowthFactor 𝓓.hG hi hν S rho r w
  refine ⟨B + 1, fun j => ?_⟩
  have hct := (hr (hf j)).constantTerm (𝓕) hN (maximalFaceIndex 𝓓.hG hi S)
    (fun a ha => (hf j).1.1 a (rationalImage_le_rationalSubgroup _ ha))
  filter_upwards [memLp_maximalFaceProfile 𝓓.hG hi hν D hK hρ S (hc Tp hT j j)] with y hy
  intro a
  exact radial_bound_of_slice (continuous_maximalFaceProfile 𝓓.hG hi hν S (K := 𝓓.K) (f j).val)
    y a w B (hy a w hw) (reverse_bound_maximalFaceProfile 𝓓.hG hi hν S (K := 𝓓.K)
      hN (f := (f j).val) hct a w y)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
