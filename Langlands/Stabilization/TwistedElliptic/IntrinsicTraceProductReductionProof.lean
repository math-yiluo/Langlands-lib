import Langlands.Stabilization.TwistedElliptic.RationalGaugeProduct
import Langlands.Stabilization.TwistedElliptic.TraceProductRescale
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartField
import Langlands.Global.AdelicGroupPolish

/-! # Rational tangent frames give trace products -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace TraceDensity

section Local

variable {F : Type u} [Field F] {B : Type v} [Group B] [TopologicalSpace B]
  [MeasurableSpace B] [IsTopologicalGroup B] {S : Subgroup B} [BorelSpace S]
  [SecondCountableTopology S] {K : Type u} [NontriviallyNormedField K] [Algebra F K]
  {d n : ℕ} {M : B → Matrix (Fin n) (Fin n) K} {m : Measure S} [m.IsHaarMeasure] [SFinite m]
  {X : Fin d → Matrix (Fin n) (Fin n) F} {mult : ℕ} {vol : ℕ → ℝ → ℝ}

/-- A single normalized chart in the given frame fixes the trace limits
    for all charts of the same matrix realization. -/
theorem LocalGaugeMeasure.toTrace (hf : ChartField K mult)
    (hM : M 1 = 1) (hM' : ∀ x y, M (x * y) = M x * M y) (hX : (gramOf X).det ≠ 0)
    (h : LocalGaugeMeasure S M (fun i => (algebraMap F K).mapMatrix (X i)) vol m)
    {w : ℝ} (hw : w = Real.sqrt (‖algebraMap F K (gramOf X).det‖ ^ mult)) :
    LocalTraceMeasure S M mult vol (w.toNNReal • m) := by
  have : ProperSpace K := hf.1
  obtain ⟨a, ht, ha⟩ := h
  have hg : a.gram.det = algebraMap F K (gramOf X).det := by
    rw [← a.gramOf_tangent, ht, RingHom.map_det, map_gramOf]
  have hn : a.gram.det ≠ 0 := by
    rw [hg]
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr hX
  have he : w = a.density mult := by rw [Chart.density, hg, hw]
  have hp := a.density_pos mult hn
  have hw' : 0 < w := he.symm ▸ hp
  have htube (b : Chart S M d) (r : ℝ) :
      Subtype.val ⁻¹' b.tube {1} r = b.param '' Metric.ball 0 r := by
    ext y
    simp [Chart.tube, Set.mem_image, eq_comm]
  simp only [htube] at ha
  refine ⟨⟨d, a, hn⟩, ?_⟩
  intro e c hc
  obtain ⟨L, hL, hL'⟩ := Chart.exists_transition_same hc hn
  obtain rfl := Chart.dimension_eq L
  let : MeasurableSpace (Fin e → K) := borel _
  have : BorelSpace (Fin e → K) := ⟨rfl⟩
  let ν : Measure (Fin e → K) := Measure.addHaar
  have h₁ := hf.control ν (c.hasStrictProduct hc hM hM')
  have h₂ := hf.control ν (a.hasStrictProduct hn hM hM')
  obtain ⟨x, hx⟩ := c.exists_volumeLimit_of_control ν m h₁
  obtain ⟨y, hy⟩ := a.exists_volumeLimit_of_control ν m h₂
  have hxy := hx.change hy h₁ h₂ (hf.2.2 ν) (hf.expansion ν) L hL hL'
  have htang : c.tangent = combine a.tangent (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap) := by
    funext i
    rw [← c.differential_single, hL.differential_eq, ContinuousLinearMap.comp_apply,
      a.differential_eq_sum]
    rfl
  have hl := ((hx.2.div hy.2 hy.1.ne').mul ha).const_mul w
  have hwc : w * (x / y * 1) = c.density mult := by
    rw [hxy, mul_one, mul_div_cancel_left₀ _ hy.1.ne', he, mul_comm]
    unfold Chart.density
    rw [← c.gramOf_tangent, htang, a.gramOf_det_linear, norm_mul, norm_pow, mul_pow,
      pow_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hwc] at hl
  simp only [htube]
  refine hl.congr' ?_
  filter_upwards [hy.2.eventually (isOpen_ne.mem_nhds hy.1.ne')] with r hr
  have hmass := (div_ne_zero_iff.mp hr).1
  have hball := (div_ne_zero_iff.mp hr).2
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hball, div_mul_div_cancel₀ hmass,
    mass_toNNReal_smul _ _ hw', mul_div_assoc]

end Local

variable {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  {n d : ℕ} {ρ : MatrixRepresentation A (Fin n)} {X : Fin d → Matrix (Fin n) (Fin n) F}
  {vol : Place F → ℕ → ℝ → ℝ}

theorem GaugeMeasureAt.toTrace [IsAffine A.X.left] [LocallyOfFiniteType A.X.hom]
    {S : Subgroup (AdelicGroupPoints F A)} {m : Measure S} {dm : ∀ p, Measure (atOnly S p)}
    {p : Place F} (h : GaugeMeasureAt S ρ X vol dm p) (hX : (gramOf X).det ≠ 0)
    (b : BoxMeasures m dm) :
    TraceMeasureAt S ρ vol (fun p => (gramFactor (gramOf X).det p).toNNReal • dm p) p := by
  have := AdelicGroupPoints.secondCountableTopology F A
  have : LocallyCompactSpace (atOnly S p) := (isClosed_atOnly b.closed p).locallyCompactSpace
  have : SecondCountableTopology (atOnly S p) :=
    (isClosed_atOnly b.closed p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := b.slice_haar p
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    refine LocalGaugeMeasure.toTrace (K := w.Completion) (ChartField.infinitePlace w)
      ?_ ?_ hX h ?_
    · simp only [map_one, Units.val_one]
    · intro x y
      simp only [map_mul, Units.val_mul]
    · rfl
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    refine LocalGaugeMeasure.toTrace (K := FiniteCompletion F v) (ChartField.finitePlace v)
      ?_ ?_ hX h ?_
    · simp only [map_one, Units.val_one]
    · intro x y
      simp only [map_mul, Units.val_mul]
    · rw [pow_one]
      rfl

/-- The determinant factors have product one. Only the slice and outside
    measures change, and the full adelic measure is the original one. -/
theorem IsGaugeProduct.toTrace {da : AdelicMeasure A} (h : IsGaugeProduct ρ vol da)
    (hA : IsConnectedReductive A) : IsTraceProduct ⊤ ρ vol da := by
  have := hA.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := hA.smooth
  obtain ⟨d, X, hX, m, dm, b, hm, hda, hdm, hb⟩ := h
  exact ⟨m, _, b.rescale (gramFactor_pos hX), hm, hda, fun p => (hdm p).toTrace hX b,
    hb.rescale (gramFactor_pos hX) (hasProd_gramFactor hX)⟩

end TraceDensity

theorem intrinsicTraceProductReduction : IntrinsicTraceProductReductionStatement.{u} := by
  intro h F _ _ G hG
  obtain ⟨vol, hvol⟩ := h hG
  refine ⟨vol, ?_⟩
  intro A hA he v hp hv n ρ hρ
  obtain ⟨da, hda, hg⟩ := hvol hA he v hp hv n ρ hρ
  exact ⟨da, hda, hg.toTrace hA⟩

end Langlands.Stabilization.TwistedElliptic
