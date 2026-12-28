import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicRightConvolutionEnveloping
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Automorphic.GroupSchemeUniformGrowthFrechet

/-! One growth exponent for all smooth convolutions on the canonical quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Classical CompactlySupported Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.RepresentationGrowth Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {d N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)

local notation "H" => AdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "dg" => (Measure.haar : Measure H)

/-- A function obtained by right smoothing an arbitrary canonical quotient
square-integrable class with a smooth compactly supported adelic test. -/
def IsCanonicalSmoothing (φ : H → ℂ) : Prop :=
  ∃ (h : H → ℂ) (v : E), IsAdelicTestFunction F G h ∧ φ = canonicalL2Smoothing h v

include hG in
/-- Uniformity of the exponent in both the kernel and the input class. -/
theorem exists_exponent_of_canonicalSmoothing (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ m : ℕ, ∀ φ : H → ℂ, IsCanonicalSmoothing φ → ∃ C : ℝ, ∀ x,
      ‖φ x‖ ≤ C * adelicSourceNorm F G rho x ^ (m : ℝ) := by
  obtain ⟨m, hMass⟩ := canonicalSubgroupConjugateGrowth hG rho hN hrho
  refine ⟨m, ?_⟩
  rintro _ ⟨h, v, hh, rfl⟩
  let f : C_c(H, ℂ) := ⟨⟨h, hh.1.1⟩, hh.2.1⟩
  obtain ⟨w, _, hPair, hw⟩ := exists_canonicalConvolutionKernel hG f
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  let L := B * ∫ a, ‖f a‖ ∂dg
  have hL : 0 ≤ L := mul_nonneg hB₀ (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨C, hC, hBound⟩ := hMass _ (f.hasCompactSupport.mul f.hasCompactSupport.inv)
  let c := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  refine ⟨Real.sqrt (L * C) * c ^ m * ‖v‖, fun x => ?_⟩
  have hpow : 1 ≤ adelicHeight F G rho x ^ m := one_le_pow₀ (one_le_adelicHeight F G rho hN x)
  have hnorm : ‖w x‖ ≤ Real.sqrt (L * C) * adelicHeight F G rho x ^ m := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hC), mul_assoc]
    refine (hw x B hB).trans (mul_le_mul_of_nonneg_left ((hBound x).trans ?_) hL)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hpow (by decide)) hC
  have he : canonicalL2Smoothing h v x = inner ℂ (w x) v := (hPair x v).2.symm
  rw [he]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)).trans
  rw [adelicHeight_eq_scalar_mul_sourceNorm, mul_pow, Real.rpow_natCast]
  dsimp [c]
  exact le_of_eq (by ring)

include hG in
/-- Differentiating a smooth convolution only changes its test kernel. -/
theorem IsCanonicalSmoothing.derivative {f : S} (hf : IsCanonicalSmoothing (evaluate F G f.val))
    (a : AdelicEnvelopingAlgebra F G hs) :
    IsCanonicalSmoothing (evaluate F G (adelicEnvelopingAction F G hs hcalc a f).val) := by
  obtain ⟨h, v, hh, heq⟩ := hf
  obtain ⟨k, hk, _, he⟩ := adelicRightConvolutionEnveloping hs hcalc a h hh
  have hv := measurable_canonicalL2Pullback v
  have hi := locallyIntegrable_canonicalL2Pullback hG v
  refine ⟨k, v, hk, ?_⟩
  funext x
  let b := finite F G x
  let t := infinite F G x
  have hsli : finitePlotSmoothSlice F G b f =
      rightConvolutionSmoothSlice hs h (canonicalL2Pullback v) hh hv hi b :=
    Subtype.ext (funext fun y => congrFun heq (pair F G y b))
  have hder := finitePlotSmoothSlice_envelopingAction F G hs hcalc a b f
  rw [hsli, he _ hv hi b] at hder
  have hval := congrArg (fun s : InfinitePlotSmoothFunctions F G => s.val t) hder
  change evaluate F G (adelicEnvelopingAction F G hs hcalc a f).val (pair F G t b) =
    canonicalL2Smoothing k v (pair F G t b) at hval
  simpa only [t, b, pair_projections] using hval

include hG in
theorem exists_uniformGrowthExponent_of_canonicalSmoothing (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) :
    ∃ R : ℝ, ∀ f : S, IsCanonicalSmoothing (evaluate F G f.val) →
      HasUniformGrowthExponent F G rho hs hcalc R f := by
  obtain ⟨m, hm⟩ := exists_exponent_of_canonicalSmoothing hG rho hN hrho
  exact ⟨m, fun f hf a => hm _ (IsCanonicalSmoothing.derivative hG hs hcalc hf a)⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem test_const_mul {h : H → ℂ} (hh : IsAdelicTestFunction F G h) (c : ℂ) :
    IsAdelicTestFunction F G (c • h) := by
  obtain ⟨L, hLo, hL⟩ := hh.1.2.2
  obtain ⟨U, hUo, hU⟩ := hh.2.2
  refine ⟨⟨hh.1.1.const_smul c, ?_, L, hLo, ?_⟩, hh.2.1.smul_left, U, hUo, ?_⟩
  · exact fun b => (InfinitePlotSmoothFunctions F G).smul_mem c (hh.1.2.1 b)
  · exact fun l hl x => congrArg (c • ·) (hL l hl x)
  · exact fun l hl x => congrArg (c • ·) (hU l hl x)

include hG in
/-- A finite convolution identity for a representative gives one smoothing.
No bound on the coefficients is needed here. -/
theorem isCanonicalSmoothing_of_reproduction {φ : H → ℂ}
    (hφ : ∀ c ∈ canonicalRationalSubgroup F G, ∀ x, φ (c * x) = φ x)
    {v : E} (hv : v =ᵐ[canonicalMeasure F G] fun q => φ q.out)
    {k : ℕ} {u : Fin k → H → ℂ} (hu : ∀ l, IsAdelicTestFunction F G (u l))
    (w : Fin k → ℂ) (heq : ∀ x, ∑ l, w l * rightConvolution F G (u l) φ x = φ x) :
    IsCanonicalSmoothing φ := by
  refine ⟨fun x => ∑ l, (w l • u l) x, v, isAdelicTestFunction_finset_sum Finset.univ
    (fun l => w l • u l) (fun l _ => test_const_mul (hu l) _), ?_⟩
  funext x
  have hi (l : Fin k) : Integrable (fun y => u l y * canonicalL2Pullback v (x * y)) dg := by
    let f : C_c(H, ℂ) := ⟨⟨u l, (hu l).1.1⟩, (hu l).2.1⟩
    obtain ⟨_, _, hpair, _⟩ := exists_canonicalConvolutionKernel hG f
    exact (hpair x v).1
  refine (heq x).symm.trans ?_
  simp only [← canonicalL2Smoothing_eq_rightConvolution hG hφ hv]
  simp only [canonicalL2Smoothing, rightConvolution, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun l _ => (hi l).const_mul (w l))]
  simp only [integral_const_mul]

end Langlands.TraceFormula.Ordinary
