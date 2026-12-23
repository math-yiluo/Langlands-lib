import Langlands.TraceFormula.TwistedDiscrete.DiscreteTraceEstimate
import Langlands.Analysis.ContinuousOperatorKernelHilbertSchmidt
import Langlands.Analysis.TraceNormBoundsProof

/-! # Hilbert–Schmidt integral kernels from the counted discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) Measure.haar)
  {W : Submodule ℂ E} [CompleteSpace W] {Z : Type*} [TopologicalSpace Z]
local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)

/-- A family at a common finite level with jointly continuous, uniformly compactly
supported iterated elliptic derivatives in the group variable. -/
structure IsEllipticTestFamily (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (f : Z → CompactTest F G) : Prop where
  level : ∃ U : OpenSubgroup (FiniteAdelicGroupPoints F G), IsCompact (U : Set (FiniteAdelicGroupPoints F G)) ∧
    ∀ z, ∀ k ∈ finiteLevel U, ∀ g, (f z).val (k * g) = (f z).val g
  regular : ∀ m : ℕ, let a := fun z => ((ellipticTest hs X)^[m] (f z)).val
    Continuous (Function.uncurry a) ∧ ∃ S : Set H, IsCompact S ∧ ∀ z g, g ∉ S → a z g = 0

variable {f : Z → CompactTest F G}

private theorem norm_sub_testCompression_le (f g : CompactTest F G) :
    ‖testCompression hρ hm W f - testCompression hρ hm W g‖ ≤ ∫ a, ‖f.val a - g.val a‖ ∂dg := by
  let π := boundedAction ρ hρ
  have hn := norm_boundedAction hρ
  have ha := aestronglyMeasurable_boundedAction dg hρ hm
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  simp only [testCompression, sub_apply, ContinuousLinearMap.comp_apply,
    ← map_sub]
  refine (W.norm_orthogonalProjectionOnto_apply_le _).trans ?_
  change ‖(∫ a, f.val a • π a (x : E) ∂dg) - (∫ a, g.val a • π a (x : E) ∂dg)‖ ≤ _
  rw [← integral_sub (isometricActionIntegrand_integrable dg π hn ha _ f.integrable (x : E))
    (isometricActionIntegrand_integrable dg π hn ha _ g.integrable (x : E))]
  simp only [← sub_smul]
  exact integratedIsometricActionLinear_bound dg π hn ha _ (f.integrable.sub g.integrable) (x : E)

private theorem continuousAt_of_norm_sub_le {Y : Type*} [NormedAddCommGroup Y]
    (A : Z → Y) (z : Z) (b : Z → ℝ) (h : Continuous b) (hz : b z = 0)
    (hb : ∀ w, ‖A w - A z‖ ≤ b w) : ContinuousAt A z := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb (hz ▸ h.continuousAt (x := z))

/-- The compressed operators depend continuously on the parameter in operator norm. -/
theorem IsEllipticTestFamily.continuous (hf : IsEllipticTestFamily hs X f) :
    Continuous fun z => testCompression hρ hm W (f z) := by
  obtain ⟨(hc : Continuous fun p : Z × H => (f p.1).val p.2), S, hS, h0⟩ := hf.regular 0
  rw [continuous_iff_continuousAt]
  intro z
  have h : Continuous fun w => ∫ g, ‖(f w).val g - (f z).val g‖ ∂dg := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support (f := fun w g => ‖(f w).val g - (f z).val g‖)
      hS (hc.sub ((f z).property.1.1.comp continuous_snd) |>.norm.continuousOn) ?_
    intro w g _ hg
    change ∀ w g, g ∉ S → (f w).val g = 0 at h0
    simp only [h0 w g hg, h0 z g hg, sub_self, norm_zero]
  exact continuousAt_of_norm_sub_le (fun w => testCompression hρ hm W (f w)) z _ h
    (by simp) (fun w => norm_sub_testCompression_le hρ hm (f w) (f z))

private theorem sum_adjoint_sq_le (A : E →L[ℂ] E) (ht : IsTraceClass A)
    (s : Set E) (b : HilbertBasis s ℂ E) (t : Finset s) :
    ∑ i ∈ t, ‖A.adjoint (b i)‖ ^ 2 ≤ ‖(1 : E →L[ℂ] E)‖ * traceNormIn b A * ‖A.adjoint‖ := by
  obtain ⟨ht', hle⟩ := ((traceNormBounds.{u,u,u,u,0} E s b A).1 ht).2.2 E s b 1 A.adjoint
  let B := ((1 : E →L[ℂ] E).comp A).comp A.adjoint
  have he (i : s) : ‖⟪b i, B (b i)⟫_ℂ‖ = ‖A.adjoint (b i)‖ ^ 2 := by
    change ‖⟪b i, A (A.adjoint (b i))⟫_ℂ‖ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  refine le_trans ?_ ((((traceNormBounds.{u,u,0,0,0} E s b B).1 ht').2.1).trans hle)
  simpa only [he] using (operatorTraceBasis E B s b ht').1.sum_le_tsum t (fun _ _ => norm_nonneg _)

variable (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (hle : W ≤ discretePart ρ)

include hW hle in
/-- Uniform control of the squared adjoint rows over a compact parameter space. -/
theorem CountedDiscreteSpectrum.uniform_adjoint_sq [CompactSpace Z] (R : CountedDiscreteSpectrum hs ρ)
    (hf : IsEllipticTestFamily hs R.X f) (s : Set W) (b : HilbertBasis s ℂ W) :
    ∃ C : ℝ, ∀ z, ∀ t : Finset s, ∑ i ∈ t, ‖(testCompression hρ hm W (f z)).adjoint (b i)‖ ^ 2 ≤ C := by
  obtain ⟨U, hU, hfix⟩ := hf.level
  let P := R.level U hU
  let a := fun z => ((ellipticTest hs R.X)^[P.b + 1] (f z)).val
  obtain ⟨hc, S, hS, h0⟩ := hf.regular (P.b + 1)
  have hI : Continuous fun z => ∫ g, ‖a z g‖ ∂dg := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support (f := fun z g => ‖a z g‖)
      hS hc.norm.continuousOn (fun z g _ hg => ?_)
    exact (congrArg norm (h0 z g hg)).trans norm_zero
  let A := fun z => testCompression hρ hm W (f z)
  have ha : Continuous A := hf.continuous hρ hm
  let c := P.C * 2 ^ P.b * 2 ^ P.b * 2
  have hB : Continuous fun z => ‖(1 : W →L[ℂ] W)‖ * (c * ∫ g, ‖a z g‖ ∂dg) * ‖(A z).adjoint‖ :=
    (continuous_const.mul (continuous_const.mul hI)).mul
      (ContinuousLinearMap.adjoint.continuous.comp ha).norm
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hB.continuousOn
  refine ⟨C, fun z t => ?_⟩
  obtain ⟨ht, hb⟩ := P.traceEstimate hρ hm hW hle (f z) (hfix z)
  exact (sum_adjoint_sq_le (A z) ht s b t).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb s b) (norm_nonneg _)) (norm_nonneg _)).trans
      (hC (mem_image_of_mem _ (mem_univ z))))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (ν : Measure K) [IsProbabilityMeasure ν]
  {q : K × K → CompactTest F G}

include hW hle in
/-- Integrating the compressed family on the full vector-valued compact picture
produces a Hilbert–Schmidt operator. -/
theorem CountedDiscreteSpectrum.isHilbertSchmidt_kernel (R : CountedDiscreteSpectrum hs ρ)
    (hq : IsEllipticTestFamily hs R.X q) :
    IsHilbertSchmidt (continuousOperatorKernel ν
      (⟨fun p => testCompression hρ hm W (q p), hq.continuous hρ hm⟩ : C(K × K, W →L[ℂ] W))) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ W
  obtain ⟨C, hc⟩ := R.uniform_adjoint_sq hρ hm hW hle hq s b
  exact isHilbertSchmidt_continuousOperatorKernel ν _ s b C fun x y => hc (x, y)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
