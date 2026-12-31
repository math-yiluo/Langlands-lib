import Langlands.Stabilization.TwistedElliptic.RationalGaugeRectangle
import Langlands.Stabilization.TwistedElliptic.TraceDensityCalibration
import Langlands.Stabilization.TwistedElliptic.IntrinsicTraceProductReductionProof

/-! # Change of gauge on one-place subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Coordinates

variable {F K : Type u} [Field F] [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
  {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] [IsAffineHom A.X.hom]
  [LocallyOfFiniteType A.X.hom] {n d : ℕ}

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

/-- Prescribe a rational tangent basis before choosing the matrix representation. -/
theorem regularParameters_of_basis (hA : Smooth A.X.hom)
    (b : Module.Basis (Fin d) F (Additive (lieKernel A F))) :
    ∃ c : RegularParameters A K d, ∀ i, c.tangent (Pi.single i 1) =
      Lie.kernelBaseChangeBasis A K b i := by
  obtain ⟨k, ⟨a⟩⟩ := exists_regularParameters A K hA
  let b' := Lie.kernelBaseChangeBasis A K b
  let L : (Fin d → K) ≃L[K] (Fin k → K) :=
    (b'.equivFun.symm.trans a.tangent.symm).toContinuousLinearEquiv
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (L.continuous.continuousAt.preimage_mem_nhds
    (show ball 0 a.radius ∈ 𝓝 (L 0) by rw [map_zero]; exact ball_mem_nhds _ a.positive))
  have hmap : Set.MapsTo L (ball 0 r) (ball 0 a.radius) := hsub
  refine ⟨⟨fun x => a.param (L x), by rw [map_zero, a.origin], r, hr,
    a.chart.comp (L.toHomeomorph.isOpenEmbedding.restrict hmap isOpen_ball),
    L.toLinearEquiv.trans a.tangent, ?_⟩, ?_⟩
  · intro f
    obtain ⟨D, hd, hD⟩ := a.strict f
    rw [← map_zero L] at hd
    exact ⟨D.comp L.toContinuousLinearMap, hd.comp 0 L.toContinuousLinearMap.hasStrictFDerivAt,
      fun v => hD (L v)⟩
  · intro i
    change a.tangent (a.tangent.symm (b'.equivFun.symm (Pi.single i 1))) = b' i
    rw [LinearEquiv.apply_symm_apply, Basis.equivFun_symm_single]

end Coordinates

section Measure

variable {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] {S : Subgroup B} [BorelSpace S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

private theorem scale_of_limits {m l : Measure S} [m.IsHaarMeasure] [l.IsHaarMeasure]
    {U : ℝ → Set S} {vol : ℝ → ℝ} {x : ℝ}
    (hm : Tendsto (fun r => (m (U r)).toReal / vol r) (𝓝[>] 0) (𝓝 x))
    (hl : Tendsto (fun r => (l (U r)).toReal / vol r) (𝓝[>] 0) (𝓝 1)) (D : Set S) :
    (m D).toReal = x * (l D).toReal := by
  let a := Measure.haarScalarFactor m l
  have he : m = a • l := Measure.isMulLeftInvariant_eq_smul _ _
  have hs (C : Set S) : (m C).toReal = (a : ℝ) * (l C).toReal := by
    rw [he, Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
  have h := hl.const_mul (a : ℝ)
  rw [mul_one] at h
  simp only [hs, mul_div_assoc] at hm
  rw [hs, tendsto_nhds_unique hm h]

private theorem limit_in_chart {F K : Type u} [Field F] [NontriviallyNormedField K] [Algebra F K]
    {n d mult : ℕ} {M : B → Matrix (Fin n) (Fin n) K}
    {m : Measure S} [m.IsHaarMeasure] {vol : ℕ → ℝ → ℝ}
    {X Y : Fin d → Matrix (Fin n) (Fin n) F} (hf : ChartField K mult)
    (hM : M 1 = 1) (hM' : ∀ x y, M (x * y) = M x * M y)
    (hX : (gramOf X).det ≠ 0) (hY : (gramOf Y).det ≠ 0)
    (h : LocalGaugeMeasure S M (fun i => (algebraMap F K).mapMatrix (X i)) vol m)
    (c : Chart S M d) (hc : c.tangent = fun i => (algebraMap F K).mapMatrix (Y i))
    {w : F → ℝ} (hw : ∀ t, w t = Real.sqrt (‖algebraMap F K t‖ ^ mult)) :
    Tendsto (fun r => (m (c.param '' ball 0 r)).toReal / vol d r) (𝓝[>] 0)
      (𝓝 (w (gramOf Y).det / w (gramOf X).det)) := by
  have hg : c.gram.det = algebraMap F K (gramOf Y).det := by
    rw [← c.gramOf_tangent, hc, RingHom.map_det, map_gramOf]
  have hn : c.gram.det ≠ 0 := hg ▸ (map_ne_zero (algebraMap F K)).mpr hY
  have hp : 0 < w (gramOf X).det := by
    rw [hw]
    exact Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr hX)) _)
  have ht := (LocalGaugeMeasure.toTrace hf hM hM' hX h (hw _)).2 d c hn
  rw [show c.density mult = w (gramOf Y).det by rw [Chart.density, hg, hw]] at ht
  refine (ht.div_const (w (gramOf X).det)).congr fun r => ?_
  rw [mass_toNNReal_smul _ _ hp, Chart.tube_one_preimage, mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']

end Measure

section Places

local instance (priority := high) gaugeRealTopology : TopologicalSpace ℝ := inferInstance

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

namespace GaugeLevel

variable (a b : GaugeLevel A d)

theorem det_ne_zero : (gramOf a.X).det ≠ 0 := by
  have := a.reductive.isAffineHom
  obtain ⟨z, hz⟩ := a.basis
  rw [hz]
  exact gramOf_det_ne_zero a.ρ a.reductive a.closed z

variable [IsAffine A.X.left] [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]

private theorem comparison_at_completion
    (z : Module.Basis (Fin d) F (Additive (lieKernel A F)))
    (hz : b.X = fun i => b.ρ.kernelDifferential F (z i))
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
    {mult : ℕ} (hf : ChartField K mult) (p : Place F)
    (e : Lie.AffinePoints A K ≃ₜ* atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)
    (π : AdelicGroupPoints F A →ₜ* Lie.AffinePoints A K) (he : ∀ x, π (e x).val = x)
    (hw : ∀ t : F, gramFactor t p = Real.sqrt (‖algebraMap F K t‖ ^ mult))
    (vol : ℕ → ℝ → ℝ)
    (ha : LocalGaugeMeasure (atOnly ⊤ p)
      (fun g => (a.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val)
      (fun i => (algebraMap F K).mapMatrix (a.X i)) vol (a.dm p))
    (hb : LocalGaugeMeasure (atOnly ⊤ p)
      (fun g => (b.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val)
      (fun i => (algebraMap F K).mapMatrix (b.X i)) vol (b.dm p))
    (D : Set (AdelicGroupPoints F A)) :
    sliceMass a.dm p D =
      (gramFactor (gramOf (fun i => a.ρ.kernelDifferential F (z i))).det p /
        gramFactor (gramOf a.X).det p) * sliceMass b.dm p D := by
  obtain ⟨c, hc⟩ := regularParameters_of_basis (K := K) a.reductive.smooth z
  have := AdelicGroupPoints.secondCountableTopology F A
  have htop : IsClosed ((⊤ : Subgroup (AdelicGroupPoints F A)) : Set (AdelicGroupPoints F A)) :=
    isClosed_univ
  have : LocallyCompactSpace (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p) :=
    (isClosed_atOnly htop p).locallyCompactSpace
  have : SecondCountableTopology (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p) :=
    (isClosed_atOnly htop p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have aux (l : GaugeLevel A d) (hl : LocalGaugeMeasure (atOnly ⊤ p)
      (fun g => (l.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val)
      (fun i => (algebraMap F K).mapMatrix (l.X i)) vol (l.dm p)) :
      Tendsto (fun r => (l.dm p ((fun v => e (c.param v)) '' ball 0 r)).toReal / vol d r)
        (𝓝[>] 0) (𝓝 (gramFactor (gramOf (fun i => l.ρ.kernelDifferential F (z i))).det p /
          gramFactor (gramOf l.X).det p)) := by
    have := l.slice p
    let M := fun g => (l.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val
    let C := c.chartOf l.ρ e M (fun x => by simp only [M, he])
    refine limit_in_chart (M := M) hf (by simp [M]) (by intro x y; simp [M]) l.det_ne_zero
      (gramOf_det_ne_zero l.ρ l.reductive l.closed z) hl C ?_ hw
    funext i
    dsimp only [C]
    rw [RegularParameters.chartOf_tangent, hc, Lie.kernelBaseChangeBasis_apply]
    exact l.ρ.tangentMatrix_naturality (Algebra.ofId F K) (z i).toMul
  have := a.slice p
  have := b.slice p
  have h := aux b hb
  rw [← hz, div_self (gramFactor_pos b.det_ne_zero p).ne'] at h
  exact scale_of_limits (aux a ha) h (Subtype.val ⁻¹' D)

omit [IsAffine A.X.left] [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
/-- The local change of scale for any test set is a ratio of two Gram factors
of rational matrices, independent of the test set. -/
theorem sliceMass_change : ∃ q : F, q ≠ 0 ∧ ∀ p D, sliceMass a.dm p D =
    (gramFactor q p / gramFactor (gramOf a.X).det p) * sliceMass b.dm p D := by
  have := a.reductive.smooth
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨z, hz⟩ := b.basis
  refine ⟨_, gramOf_det_ne_zero a.ρ a.reductive a.closed z, ?_⟩
  intro p D
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact comparison_at_completion a b z hz (ChartField.infinitePlace w) (.inl w)
      (topSliceEquiv (A := A) (.inl w)) (atInfinitePlace F A w) (atPlace_topSliceEquiv (A := A) (.inl w))
      (fun _ => rfl) (gaugeBall (.inl w)) (a.gauge (.inl w)) (b.gauge (.inl w)) D
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact comparison_at_completion a b z hz (ChartField.finitePlace v) (.inr v)
      (topSliceEquiv (A := A) (.inr v)) (atFinitePlace F A v) (atPlace_topSliceEquiv (A := A) (.inr v))
      (fun _ => by rw [pow_one]; rfl) (gaugeBall (.inr v)) (a.gauge (.inr v)) (b.gauge (.inr v)) D

end GaugeLevel

end Places

end Langlands.Stabilization.TwistedElliptic.TraceDensity
