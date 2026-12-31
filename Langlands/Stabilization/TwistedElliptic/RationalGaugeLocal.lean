import Langlands.Stabilization.TwistedElliptic.RationalGaugeLevels
import Langlands.Stabilization.TwistedElliptic.TraceDensityRegularMatrix
import Langlands.Stabilization.TwistedElliptic.TraceDensityNondegenerate
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartProduct

/-! # Local gauge measures for a prescribed rational Lie basis -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Chart

variable {F K : Type u} [Field F] [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
  {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] [IsAffineHom A.X.hom]
  [LocallyOfFiniteType A.X.hom] {n d : ℕ}
  {B : Type v} [Group B] [TopologicalSpace B] {S : Subgroup B}

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

local instance (priority := high) gaugeKernelAdd {R : Type u} [CommRing R] [Algebra F R] :
    AddCommMonoid (Additive (lieKernel A R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup A)).toAddCommMonoid

/-- Change the regular parameters linearly so that the tangent matrices
are the images of a prescribed rational basis. -/
theorem exists_chart_of_basis (hA : Smooth A.X.hom) (ρ : MatrixRepresentation A (Fin n))
    (b : Module.Basis (Fin d) F (Additive (lieKernel A F)))
    (e : Lie.AffinePoints A K ≃ₜ* S) (M : B → Matrix (Fin n) (Fin n) K)
    (he : ∀ x, M (e x).val = (ρ.affineMatrix (CommAlgCat.of F K) x).val) :
    ∃ c : Chart S M d, c.tangent = fun i =>
      (algebraMap F K).mapMatrix (ρ.kernelDifferential F (b i)) := by
  obtain ⟨k, ⟨a⟩⟩ := exists_regularParameters A K hA
  let b' := Lie.kernelBaseChangeBasis A K b
  let L : (Fin d → K) ≃L[K] (Fin k → K) :=
    (b'.equivFun.symm.trans a.tangent.symm).toContinuousLinearEquiv
  have hL (i : Fin d) : a.tangent (L (Pi.single i 1)) = b' i := by
    change a.tangent (a.tangent.symm (b'.equivFun.symm _)) = b' i
    rw [LinearEquiv.apply_symm_apply, Basis.equivFun_symm_single]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (L.continuous.continuousAt.preimage_mem_nhds
    (show ball 0 a.radius ∈ 𝓝 (L 0) by rw [map_zero]; exact ball_mem_nhds _ a.positive))
  let c := a.chartOf ρ e M he
  have hmap : Set.MapsTo L (ball 0 r) (ball 0 c.radius) := hsub
  refine ⟨⟨fun x => c.param (L x), by rw [map_zero, c.origin], r, hr,
    c.chart.comp (L.toHomeomorph.isOpenEmbedding.restrict hmap isOpen_ball),
    fun i j => (c.deriv i j).comp L.toContinuousLinearMap, ?_⟩, ?_⟩
  · intro i j
    exact (show HasStrictFDerivAt (fun x => M (c.param x) i j) (c.deriv i j) (L 0) by
      rw [map_zero]; exact c.strict i j).comp 0 L.toContinuousLinearMap.hasStrictFDerivAt
  · funext i
    have hn : ρ.kernelDifferential K (b' i) =
        (algebraMap F K).mapMatrix (ρ.kernelDifferential F (b i)) := by
      rw [show b' i = _ from Lie.kernelBaseChangeBasis_apply A K b i]
      exact ρ.tangentMatrix_naturality (Algebra.ofId F K) (b i).toMul
    rw [← hn, ← hL]
    ext j l
    exact (a.strict_matrix ρ j l).choose_spec.2 _

end Chart

section Measure

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K]
  {n d mult : ℕ} {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] {S : Subgroup B} [LocallyCompactSpace S]
  [SecondCountableTopology S] {M : B → Matrix (Fin n) (Fin n) K}

/-- Normalize Haar measure by its positive leading coefficient in the chart. -/
theorem Chart.exists_localGaugeMeasure (c : Chart S M d) (hK : ChartField K mult)
    (hg : c.gram.det ≠ 0) (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y) :
    ∃ m : Measure S, m.IsHaarMeasure ∧ LocalGaugeMeasure S M c.tangent (additiveBall K) m := by
  let := borel (Fin d → K)
  let : BorelSpace (Fin d → K) := ⟨rfl⟩
  let ν : Measure (Fin d → K) := Measure.addHaar
  let m : Measure S := Measure.haar
  obtain ⟨a, ha, hlim⟩ := c.exists_volumeLimit_of_control ν m
    (hK.control ν (c.hasStrictProduct hg h1 hm))
  let q : ℝ≥0 := ⟨a⁻¹, (inv_pos.mpr ha).le⟩
  have hq : 0 < q := inv_pos.mpr ha
  refine ⟨q • m, Measure.IsHaarMeasure.nnreal_smul m hq.ne', c, rfl, ?_⟩
  have ht := hlim.const_mul (q : ℝ)
  rw [show (q : ℝ) * a = 1 from inv_mul_cancel₀ ha.ne'] at ht
  refine ht.congr fun r => ?_
  have heq : (Subtype.val : S → B) ⁻¹' c.tube {1} r = c.param '' ball 0 r := by
    ext g
    constructor
    · rintro ⟨x, hx, _, rfl, h⟩
      rw [mul_one] at h
      exact ⟨x, hx, Subtype.ext h.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, 1, rfl, (mul_one _).symm⟩
  rw [heq, Measure.smul_apply, ENNReal.toReal_smul, ← mul_div_assoc]
  rfl

end Measure

section Places

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] [IsAffineHom A.X.hom]
  [LocallyOfFiniteType A.X.hom] {n d : ℕ}

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

/-- The identity inclusion, with the topology of the top subgroup. -/
def topInclusion (B : Type v) [Group B] [TopologicalSpace B] : B ≃ₜ* (⊤ : Subgroup B) where
  toMulEquiv := Subgroup.topEquiv.symm
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

omit [IsAffine A.X.left] [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
theorem top_placewise : IsPlacewise (⊤ : Subgroup (AdelicGroupPoints F A)) (fun _ => ⊤) := by
  intro g
  simp

/-- The copy of the local group supported at a single place. -/
def topSliceEquiv (p : Place F) : PlaceGroupPoints F A p ≃ₜ*
    atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p :=
  (topInclusion _).trans (top_placewise.atOnlyEquiv p)

omit [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
theorem atPlace_topSliceEquiv (p : Place F) (x : PlaceGroupPoints F A p) :
    atPlace F A p (topSliceEquiv p x).val = x := atPlace_ofPlace_same F A p x

private theorem gaugeAtCompletion (hA : IsConnectedReductive A) (ρ : MatrixRepresentation A (Fin n))
    (hρ : IsClosedSubgroup ρ) (b : Module.Basis (Fin d) F (Additive (lieKernel A F)))
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] [Algebra F K]
    {mult : ℕ} (hK : ChartField K mult) (p : Place F)
    (e : Lie.AffinePoints A K ≃ₜ* atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)
    (π : AdelicGroupPoints F A →ₜ* Lie.AffinePoints A K) (he : ∀ x, π (e x).val = x) :
    ∃ m : Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p),
      m.IsHaarMeasure ∧ LocalGaugeMeasure (atOnly ⊤ p)
        (fun g => (ρ.affineMatrix (CommAlgCat.of F K) (π g)).val)
        (fun i => (algebraMap F K).mapMatrix (ρ.kernelDifferential F (b i))) (additiveBall K) m := by
  let M := fun g => (ρ.affineMatrix (CommAlgCat.of F K) (π g)).val
  obtain ⟨c, hc⟩ := exists_chart_of_basis hA.smooth ρ b e M (fun x => by simp only [M, he])
  have hg : c.gram.det ≠ 0 := by
    rw [← c.gramOf_tangent, hc, ← map_gramOf, ← RingHom.map_det]
    exact (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr
      (gramOf_det_ne_zero ρ hA hρ b)
  have htop : IsClosed ((⊤ : Subgroup (AdelicGroupPoints F A)) : Set (AdelicGroupPoints F A)) := isClosed_univ
  have : LocallyCompactSpace (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p) :=
    (isClosed_atOnly htop p).locallyCompactSpace
  have := AdelicGroupPoints.secondCountableTopology F A
  have : SecondCountableTopology (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p) :=
    (isClosed_atOnly htop p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  rw [← hc]
  exact c.exists_localGaugeMeasure hK hg (by simp [M]) (by intro x y; simp [M])

/-- Local Haar measures normalized by the prescribed basis at every place. -/
theorem exists_gauge_slices (hA : IsConnectedReductive A) (ρ : MatrixRepresentation A (Fin n))
    (hρ : IsClosedSubgroup ρ) (b : Module.Basis (Fin d) F (Additive (lieKernel A F))) :
    ∃ dm : ∀ p, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p),
      (∀ p, (dm p).IsHaarMeasure) ∧ ∀ p, GaugeMeasureAt ⊤ ρ
        (fun i => ρ.kernelDifferential F (b i)) gaugeBall dm p := by
  have aux (p : Place F) :
      ∃ m : Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p), m.IsHaarMeasure ∧
        ∀ dm : ∀ q, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) q),
          dm p = m → GaugeMeasureAt ⊤ ρ (fun i => ρ.kernelDifferential F (b i)) gaugeBall dm p := by
    cases p with
    | inl w =>
      let : NontriviallyNormedField w.Completion :=
        Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
      let := (ChartField.infinitePlace w).1
      obtain ⟨m, hm, h⟩ := gaugeAtCompletion hA ρ hρ b (ChartField.infinitePlace w)
        (.inl w) (topSliceEquiv (A := A) (.inl w)) (atInfinitePlace F A w) (atPlace_topSliceEquiv (A := A) (.inl w))
      refine ⟨m, hm, fun dm hdm => ?_⟩
      rw [GaugeMeasureAt, hdm]
      exact h
    | inr v =>
      let : NontriviallyNormedField (FiniteCompletion F v) :=
        Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
      let := (ChartField.finitePlace v).1
      obtain ⟨m, hm, h⟩ := gaugeAtCompletion hA ρ hρ b (ChartField.finitePlace v)
        (.inr v) (topSliceEquiv (A := A) (.inr v)) (atFinitePlace F A v) (atPlace_topSliceEquiv (A := A) (.inr v))
      refine ⟨m, hm, fun dm hdm => ?_⟩
      rw [GaugeMeasureAt, hdm]
      exact h
  choose dm hdm h using aux
  exact ⟨dm, hdm, fun p => h p dm rfl⟩

end Places

end Langlands.Stabilization.TwistedElliptic.TraceDensity
