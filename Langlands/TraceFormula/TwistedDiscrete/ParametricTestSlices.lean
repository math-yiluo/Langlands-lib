import Langlands.TraceFormula.TwistedDiscrete.DiscreteTestKernel

/-! # Smooth slices of compactly parametrized adelic tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open AlgebraicGeometry CategoryTheory Filter NumberField Topology Set
open scoped CategoryTheory.MonObj ContDiff Manifold
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ V B}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y]
  {Z : Type*} [TopologicalSpace Z] {a : Z → Y}

private theorem contMDiff_partial_kernelD [IsManifold J ∞ Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (X : E) {φ : Y × L → ℂ} (hφ : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞
      (fun p : Y × L => mvfderiv 𝓘(ℝ, E) (fun t : L => φ (p.1, t⁻¹ * p.2)) 1 X) := by
  let g := fun p : (Y × L) × L => φ (p.1.1, p.2⁻¹ * p.1.2)
  have hg : ContMDiff ((J.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞ g :=
    hφ.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_snd.inv.mul (contMDiff_snd.comp contMDiff_fst)))
  intro p₀
  have hd := (hg.contMDiffAt (x := (p₀, (1 : L)))).mfderiv_apply (m := ∞) (x₀ := p₀)
    (fun p t => g (p, t)) (fun _ : Y × L => (1 : L))
    (fun p : Y × L => p) (fun _ : Y × L => X)
    contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  have hc (p : Y × L) : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
      (fun _ : Y × L => (1 : L)) (fun p : Y × L => g (p, 1))
      (fun p : Y × L => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun t => g (p, t)) 1) p₀ p =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun t => g (p, t)) 1 := by
    rw [inTangentCoordinates_eq]
    · rw [tangentBundleCore_coordChange_model_space]
      have he : (tangentBundleCore 𝓘(ℝ, E) L).coordChange
          (achart E (1 : L)) (achart E (1 : L)) 1 = ContinuousLinearMap.id ℝ E := by
        ext X
        exact tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (1 : L))
      rw [he, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    · exact mem_chart_source E (1 : L)
    · simp
  simp_rw [hc] at hd
  exact hd

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {f : Z → CompactTest F G}
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- Locally in the parameter and the finite variable, all archimedean values
come from one smooth function evaluated at an auxiliary manifold parameter. -/
def HasSmoothTestSlices (hs : SmoothOfRelativeDimension d G.X.hom)
    (J : ModelWithCorners ℝ V B) (a : Z → Y) (f : Z → CompactTest F G) : Prop :=
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  ∀ p : Z × Hf, ∃ φ : Y × H∞ → ℂ, ContMDiff (J.prod I∞) 𝓘(ℝ, ℂ) ∞ φ ∧
    ∀ᶠ q in 𝓝 p, ∀ x : H∞, (f q.1).val (pair F G x q.2) = φ (a q.1, x)

/-- A continuous choice of the auxiliary parameter gives joint continuity. -/
theorem HasSmoothTestSlices.continuous (hf : HasSmoothTestSlices hs J a f) (ha : Continuous a) :
    Continuous fun p : Z × H => (f p.1).val p.2 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨φ, hφ, he⟩ := hf (p.1, finite F G p.2)
  have hc : Continuous fun q : Z × H => φ (a q.1, infinite F G q.2) :=
    hφ.continuous.comp ((ha.comp continuous_fst).prodMk ((infinite F G).continuous.comp continuous_snd))
  apply hc.continuousAt.congr
  have hq : Continuous fun q : Z × H => (q.1, finite F G q.2) :=
    continuous_fst.prodMk ((finite F G).continuous.comp continuous_snd)
  filter_upwards [(hq.tendsto p).eventually he] with q h
  exact (h (infinite F G q.2)).symm.trans (congrArg (f q.1).val (pair_projections F G q.2))

variable [IsManifold J ∞ Y]

/-- The inverse left derivative in the group variable preserves smooth slices. -/
theorem HasSmoothTestSlices.kernelD (hf : HasSmoothTestSlices hs J a f) (X : smoothModel F d) :
    HasSmoothTestSlices hs J a (fun z => kernelD hs X (f z)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  intro p
  obtain ⟨φ, hφ, he⟩ := hf p
  refine ⟨_, contMDiff_partial_kernelD X hφ, ?_⟩
  filter_upwards [he] with q hq
  intro x
  apply congrArg (fun h : H∞ → ℂ => mvfderiv I∞ h 1 X)
  funext t
  rw [ofInfinite_eq_pair, pair_mul, one_mul, hq]

/-- Smooth slices are stable under the full elliptic operator. -/
theorem HasSmoothTestSlices.elliptic (hf : HasSmoothTestSlices hs J a f) (X : Fin n → smoothModel F d) :
    HasSmoothTestSlices hs J a (fun z => ellipticTest hs X (f z)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro p
  obtain ⟨φ, hφ, he⟩ := hf p
  choose ψ hψ heψ using fun i => ((hf.kernelD (X i)).kernelD (X i)) p
  refine ⟨fun q => φ q - ∑ i, ψ i q, hφ.sub (contMDiff_finsetSum (fun i _ => hψ i)), ?_⟩
  filter_upwards [he, eventually_all.mpr heψ] with q hq h
  intro x
  exact congrArg₂ (· - ·) (hq x) (Finset.sum_congr rfl fun i _ => h i x)

private theorem tsupport_elliptic_subset (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (f : CompactTest F G) :
    tsupport (ellipticTest hs X f).val ⊆ tsupport f.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro g hg
  by_contra hn
  have hz (i : Fin n) : (kernelD hs (X i) (kernelD hs (X i) f)).val g = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hn ((rightConvolutionKernelDerivative_isTestFunction hs (X i) f.property).2
      ((rightConvolutionKernelDerivative_isTestFunction hs (X i) (kernelD hs (X i) f).property).2 h))
  apply hg
  change f.val g - ∑ i, (kernelD hs (X i) (kernelD hs (X i) f)).val g = 0
  simp [hz, image_eq_zero_of_notMem_tsupport hn]

/-- Only the undifferentiated supports and a common left level are needed. -/
theorem HasSmoothTestSlices.family (hf : HasSmoothTestSlices hs J a f) (ha : Continuous a)
    (X : Fin n → smoothModel F d) {U : OpenSubgroup Hf} (hU : IsCompact (U : Set Hf))
    (hl : ∀ z, ∀ k ∈ finiteLevel U, ∀ g, (f z).val (k * g) = (f z).val g)
    {S : Set H} (hS : IsCompact S) (hsub : ∀ z, tsupport (f z).val ⊆ S) :
    IsEllipticTestFamily hs X f := by
  refine ⟨⟨U, hU, hl⟩, fun m => ?_⟩
  have h : HasSmoothTestSlices hs J a (fun z => (ellipticTest hs X)^[m] (f z)) ∧
      ∀ z, tsupport ((ellipticTest hs X)^[m] (f z)).val ⊆ S := by
    induction m with
    | zero => exact ⟨hf, hsub⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨ih.1.elliptic X, fun z => (tsupport_elliptic_subset hs X _).trans (ih.2 z)⟩
  exact ⟨h.1.continuous ha, S, hS, fun z g hg => image_eq_zero_of_notMem_tsupport (fun hmem => hg (h.2 z hmem))⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
