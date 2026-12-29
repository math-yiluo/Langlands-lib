import Langlands.Stabilization.TwistedElliptic.TraceDensityTransition
import Langlands.Stabilization.TwistedElliptic.TraceDensityExpansion

/-! # Volume coefficients under changes of chart -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

/-- The linear change of variables formula on parameter balls for the
specified exponent of the field norm. -/
def HasLinearScaling (K : Type*) [NontriviallyNormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [MeasurableSpace E]
    (ν : Measure E) (mult : ℕ) : Prop :=
  ∀ (L : E ≃L[K] E) (r : ℝ), 0 < r →
    (ν (L '' ball (0 : E) r)).toReal =
      ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ mult * (ν (ball 0 r)).toReal

namespace Chart

variable {B K : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  {n n' d e : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
  {N : B → Matrix (Fin n') (Fin n') K} {c : Chart S M d} {a : Chart S N d}

theorem dimension_eq (L : (Fin d → K) ≃L[K] (Fin e → K)) : d = e := by
  simpa using L.toLinearEquiv.finrank_eq

theorem isOpen_image (c : Chart S M d) (D : Set (Fin d → K)) (hD : IsOpen D)
    (hs : D ⊆ ball 0 c.radius) : IsOpen (c.param '' D) := by
  have h := c.chart.isOpenMap (Subtype.val ⁻¹' D) (hD.preimage continuous_subtype_val)
  convert h using 1
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hs hx⟩, hx, he⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

variable [MeasurableSpace (Fin d → K)] [BorelSpace (Fin d → K)] [ProperSpace (Fin d → K)]
  [IsTopologicalGroup B] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  {ν : Measure (Fin d → K)} {m : Measure S} [ν.IsAddHaarMeasure] [m.IsHaarMeasure] [SFinite m]
  {b b' : ℝ} {mult : ℕ}

theorem HasVolumeLimit.bounds (h : c.HasVolumeLimit ν m b) (hf : HasBallControl c.param ν) :
    BoundsOpenVolume c.param ν m b :=
  hf.boundsOpenVolume c.positive c.continuousOn_param c.injOn_param c.isOpen_image h.1 h.2

omit [IsTopologicalGroup B] [BorelSpace S] [SecondCountableTopology S] [SFinite m]
  [MeasurableSpace (Fin d → K)] [BorelSpace (Fin d → K)] in
theorem image_eventually_finite (c : Chart S M d) (m : Measure S) [IsFiniteMeasureOnCompacts m] :
    ∀ᶠ r : ℝ in 𝓝[>] 0, m (c.param '' ball 0 r) ≠ ∞ := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c.positive)] with r hr
  exact ((measure_mono (Set.image_mono ball_subset_closedBall)).trans_lt
    ((isCompact_closedBall (0 : Fin d → K) r).image_of_continuousOn
      (c.continuousOn_param.mono (closedBall_subset_ball hr))).measure_lt_top).ne

private theorem compare_aux (hc : c.HasVolumeLimit ν m b) (ha : a.HasVolumeLimit ν m b')
    (hf : HasBallControl a.param ν) (hs : HasLinearScaling K ν mult)
    (hex : ∀ T : (Fin d → K) → (Fin d → K), T 0 = 0 →
      HasFDerivAt T (ContinuousLinearMap.id K _) 0 → HasSmallBallExpansion T ν)
    (L : (Fin d → K) ≃L[K] (Fin d → K)) (ht : a.Transition c L.symm.toContinuousLinearMap) :
    b' * ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ mult ≤ b := by
  obtain ⟨φ, h0, hd, he⟩ := ht
  have hl := L.continuous.continuousAt (x := 0)
  have hd' : HasFDerivAt (φ ∘ L) (ContinuousLinearMap.id K _) 0 := by
    have hd0 : HasStrictFDerivAt φ L.symm.toContinuousLinearMap (L 0) := by simpa using hd
    convert! (hd0.comp 0 L.toContinuousLinearMap.hasStrictFDerivAt).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun x => (L.symm_apply_apply x).symm
  apply (ha.bounds hf).compare hc.2 (c.image_eventually_finite m) hl (map_zero L)
    L.isOpenMap (hs L) (hex _ (by simp [h0]) hd')
  rw [ContinuousAt, map_zero] at hl
  exact hl.eventually he

theorem HasVolumeLimit.change (hc : c.HasVolumeLimit ν m b) (ha : a.HasVolumeLimit ν m b')
    (hf : HasBallControl c.param ν) (hg : HasBallControl a.param ν) (hs : HasLinearScaling K ν mult)
    (hex : ∀ T : (Fin d → K) → (Fin d → K), T 0 = 0 →
      HasFDerivAt T (ContinuousLinearMap.id K _) 0 → HasSmallBallExpansion T ν)
    (L : (Fin d → K) ≃L[K] (Fin d → K)) (ht : c.Transition a L.toContinuousLinearMap)
    (ht' : a.Transition c L.symm.toContinuousLinearMap) :
    b = b' * ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ mult := by
  refine le_antisymm ?_ (compare_aux hc ha hg hs hex L ht')
  have hle := compare_aux ha hc hf hs hex L.symm ht
  have hh := mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg
    (LinearMap.det L.toLinearEquiv.toLinearMap)) mult)
  have hlin : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => L.symm_apply_apply x
  rwa [mul_assoc, ← mul_pow, ← norm_mul, ← LinearMap.det_comp, hlin,
    LinearMap.det_id, norm_one, one_pow, mul_one] at hh

end Chart

end Langlands.Stabilization.TwistedElliptic.TraceDensity
