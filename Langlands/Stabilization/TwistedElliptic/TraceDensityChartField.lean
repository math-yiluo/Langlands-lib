import Langlands.Stabilization.TwistedElliptic.TraceDensityVolumeChange
import Langlands.Global.LocalModularCharacter.PlaceGlue
import Langlands.Global.LocalModularCharacter.LocalScaling
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # The parameter field at a place of a number field -/

noncomputable section

open MeasureTheory Topology Metric
open scoped NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open Global Global.LocalModularCharacter

/-- The metric and additive scaling properties used for trace density charts. -/
def ChartField (K : Type*) [NontriviallyNormedField K] (mult : ℕ) : Prop :=
  ProperSpace K ∧ (IsUltrametricDist K ∨ ∃ _ : NormedSpace ℝ K, FiniteDimensional ℝ K) ∧
  ∀ {d : ℕ} [MeasurableSpace (Fin d → K)] [BorelSpace (Fin d → K)]
    (ν : Measure (Fin d → K)) [ν.IsAddHaarMeasure], HasLinearScaling K ν mult

section Place

variable {F : Type*} [Field F] [NumberField F]

set_option backward.isDefEq.respectTransparency false in
theorem ChartField.infinitePlace (w : InfinitePlace F) :
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    ChartField w.Completion w.mult := by
  let : NontriviallyNormedField w.Completion :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  obtain ⟨nr, fd⟩ := exists_normedSpace_real_infiniteCompletion w
  have hp : ProperSpace w.Completion := FiniteDimensional.proper_real _
  refine ⟨hp, Or.inr ⟨nr, fd⟩, ?_⟩
  intro d ms bs ν hν L r _
  let A : (Fin d → w.Completion) ≃ₜ+ (Fin d → w.Completion) := placeLinearContinuousAddEquiv F (.inl w) L.toLinearEquiv
  have h := measure_image_eq_addEquivAddHaarChar_mul ν A (ball 0 r)
  have hchar : addEquivAddHaarChar A = ‖(LinearEquiv.det L.toLinearEquiv : w.Completion)‖₊ ^ w.mult :=
    @addEquivAddHaarChar_placeLinear_eq_placeNorm F _ _ (.inl w) d ms bs L.toLinearEquiv
  rw [hchar] at h
  change (ν (A '' ball 0 r)).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnnorm,
    LinearEquiv.coe_det]

set_option backward.isDefEq.respectTransparency false in
theorem ChartField.finitePlace (v : FinitePlace F) :
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    ChartField (FiniteCompletion F v) 1 := by
  let : NontriviallyNormedField (FiniteCompletion F v) :=
    Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
  have : LocallyCompactSpace (FiniteCompletion F v) := placeCompletion.locallyCompactSpace F (.inr v)
  have hp : ProperSpace (FiniteCompletion F v) := ProperSpace.of_locallyCompactSpace (FiniteCompletion F v)
  refine ⟨hp, Or.inl inferInstance, ?_⟩
  intro d ms bs ν hν L r _
  let A : (Fin d → FiniteCompletion F v) ≃ₜ+ (Fin d → FiniteCompletion F v) := placeLinearContinuousAddEquiv F (.inr v) L.toLinearEquiv
  have h := measure_image_eq_addEquivAddHaarChar_mul ν A (ball 0 r)
  have hchar : addEquivAddHaarChar A = ‖(LinearEquiv.det L.toLinearEquiv : FiniteCompletion F v)‖₊ :=
    @addEquivAddHaarChar_placeLinear_eq_placeNorm F _ _ (.inr v) d ms bs L.toLinearEquiv
  rw [hchar] at h
  change (ν (A '' ball 0 r)).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, LinearEquiv.coe_det, pow_one]

end Place

variable {K : Type*} [NontriviallyNormedField K] {mult d : ℕ}
  [MeasurableSpace (Fin d → K)] [BorelSpace (Fin d → K)] (ν : Measure (Fin d → K))
  [ν.IsAddHaarMeasure]

theorem ChartField.control (h : ChartField K mult) {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f : (Fin d → K) → G} (hf : HasStrictProduct K f) :
    HasBallControl f ν := by
  rcases h.2.1 with hu | ⟨nr, fd⟩
  · exact hf.ultrametric ν
  · exact hf.archimedean ν

theorem ChartField.expansion (h : ChartField K mult) (T : (Fin d → K) → (Fin d → K))
    (h0 : T 0 = 0) (hd : HasFDerivAt T (ContinuousLinearMap.id K _) 0) :
    HasSmallBallExpansion T ν := by
  rcases h.2.1 with hu | ⟨nr, fd⟩
  · exact HasSmallBallExpansion.ultrametric ν h0 hd
  · exact HasSmallBallExpansion.archimedean ν h0 hd

end Langlands.Stabilization.TwistedElliptic.TraceDensity
