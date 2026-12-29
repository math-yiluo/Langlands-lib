import Langlands.Stabilization.TwistedElliptic.TraceDensityDifferential
import Langlands.Stabilization.TwistedElliptic.TraceDensityStrictProduct

/-! # Multiplication and positive local volume limits in matrix charts -/

noncomputable section

open Topology Filter Metric MeasureTheory
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart

variable {B K : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  {n d : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d)

theorem continuousOn_param : ContinuousOn c.param (ball 0 c.radius) :=
  continuousOn_iff_continuous_domRestrict.mpr c.chart.continuous

theorem continuousAt_param : ContinuousAt c.param 0 :=
  c.continuousOn_param.continuousAt (ball_mem_nhds _ c.positive)

theorem injOn_param : Set.InjOn c.param (ball 0 c.radius) := by
  intro x hx y hy he
  exact congrArg Subtype.val (c.chart.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)

theorem isOpen_image_ball {r : ℝ} (hr : r ≤ c.radius) : IsOpen (c.param '' ball 0 r) := by
  have h := c.chart.isOpenMap (Subtype.val ⁻¹' ball 0 r) (isOpen_ball.preimage continuous_subtype_val)
  convert h using 1
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, ball_subset_ball hr hx⟩, hx, he⟩,
    fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

theorem image_mem_nhds {s : Set (Fin d → K)} (hs : s ∈ 𝓝 0) : c.param '' s ∈ 𝓝 1 := by
  obtain ⟨r, hr, hs'⟩ := Metric.mem_nhds_iff.mp hs
  refine mem_of_superset ((c.isOpen_image_ball (min_le_left c.radius r)).mem_nhds
    ⟨0, mem_ball_self (lt_min c.positive hr), c.origin⟩) ?_
  exact Set.image_mono ((ball_subset_ball (min_le_right _ _)).trans hs')

variable [CompleteSpace K]

private theorem matrix_product_strict (h1 : M 1 = 1) :
    HasStrictFDerivAt (fun z : (Fin d → K) × (Fin d → K) =>
      M (c.param z.1) * M (c.param z.2))
      (c.differential.comp (ContinuousLinearMap.fst K _ _ + ContinuousLinearMap.snd K _ _))
      (0, 0) := by
  let E := Fin d → K
  have hfst := c.differential_strict.comp ((0, 0) : E × E)
    (ContinuousLinearMap.fst K E E).hasStrictFDerivAt
  have hsnd := c.differential_strict.comp ((0, 0) : E × E)
    (ContinuousLinearMap.snd K E E).hasStrictFDerivAt
  convert! hfst.mul' hsnd using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [c.origin, h1, add_comm]
  rfl

variable [IsTopologicalGroup B]

theorem hasStrictProduct (hg : c.gram.det ≠ 0) (h1 : M 1 = 1)
    (hm : ∀ x y : B, M (x * y) = M x * M y) : HasStrictProduct K c.param := by
  obtain ⟨g, L, hd, hL, hi⟩ := c.exists_retraction hg
  let p := fun z : (Fin d → K) × (Fin d → K) => g (M (c.param z.1) * M (c.param z.2))
  have h0 : g (M 1) = 0 := by simpa [c.origin] using hi.self_of_nhds
  refine ⟨c.origin, c.continuousAt_param, fun _ ht => c.image_mem_nhds (ball_mem_nhds _ ht),
    ⟨_, c.positive, c.injOn_param⟩, p, ?_, ?_, ?_⟩
  · simpa [p, c.origin, h1] using h0
  · have hd' : HasStrictFDerivAt g L (M (c.param 0) * M (c.param 0)) := by
      simpa [c.origin, h1] using hd
    convert! hd'.comp (0, 0) (c.matrix_product_strict h1) using 1
    apply ContinuousLinearMap.ext
    intro z
    exact (hL _).symm
  · have ht : Tendsto (fun z : (Fin d → K) × (Fin d → K) => c.param z.1 * c.param z.2)
        (𝓝 (0, 0)) (𝓝 1) := by
      have hc := c.continuousAt_param
      simpa [Function.comp_def, c.origin] using
        (hc.tendsto.comp (continuousAt_fst (p := ((0, 0) : (Fin d → K) × (Fin d → K)))).tendsto).mul
          (hc.tendsto.comp (continuousAt_snd (p := ((0, 0) : (Fin d → K) × (Fin d → K)))).tendsto)
    filter_upwards [ht (c.image_mem_nhds hi)] with z hz
    obtain ⟨x, hx, hx'⟩ := hz
    change c.param x = c.param z.1 * c.param z.2 at hx'
    change g (M (c.param x)) = x at hx
    dsimp [p]
    rw [← hm, ← Subgroup.coe_mul, ← hx', hx]

variable [MeasurableSpace (Fin d → K)] [MeasurableSpace S]

/-- The local Haar density in a fixed system of parameters, relative to
an additive measure on the parameter space. -/
def HasVolumeLimit (ν : Measure (Fin d → K)) (m : Measure S) (b : ℝ) : Prop :=
  0 < b ∧ Tendsto (fun r =>
    (m (c.param '' ball 0 r)).toReal / (ν (ball 0 r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 b)

variable [BorelSpace (Fin d → K)] [BorelSpace S] [SecondCountableTopology S]
  (ν : Measure (Fin d → K)) (m : Measure S) [ν.IsAddHaarMeasure] [m.IsHaarMeasure] [SFinite m]

omit [CompleteSpace K] in
theorem exists_volumeLimit_of_control [ProperSpace (Fin d → K)] (h : HasBallControl c.param ν) :
    ∃ b, c.HasVolumeLimit ν m b :=
  HasBallControl.limit _ ν m h c.positive c.continuousOn_param c.injOn_param
    (fun _ _ ht => c.isOpen_image_ball ht.le)

theorem exists_volumeLimit_ultrametric [ProperSpace (Fin d → K)] [IsUltrametricDist (Fin d → K)]
    (hg : c.gram.det ≠ 0) (h1 : M 1 = 1) (hm : ∀ x y : B, M (x * y) = M x * M y) :
    ∃ b, c.HasVolumeLimit ν m b :=
  c.exists_volumeLimit_of_control ν m ((c.hasStrictProduct hg h1 hm).ultrametric ν)

theorem exists_volumeLimit_archimedean [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hg : c.gram.det ≠ 0) (h1 : M 1 = 1) (hm : ∀ x y : B, M (x * y) = M x * M y) :
    ∃ b, c.HasVolumeLimit ν m b :=
  c.exists_volumeLimit_of_control ν m ((c.hasStrictProduct hg h1 hm).archimedean ν)

end Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart
