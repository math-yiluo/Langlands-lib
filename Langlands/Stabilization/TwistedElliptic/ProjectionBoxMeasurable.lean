import Langlands.Stabilization.TwistedElliptic.TraceDensityChartField
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartProduct
import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Measurability of shrinking adelic chart boxes -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open Global GroupScheme

universe u v

variable {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {n d : ℕ}

/-- Small tubes are continuous images of open balls over a proper field. -/
theorem Chart.eventually_isSigmaCompact [ProperSpace K] {S : Subgroup B}
    {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSigmaCompact (c.tube {1} r) := by
  filter_upwards [(eventually_lt_nhds c.positive).filter_mono nhdsWithin_le_nhds] with r hr
  let U := ball (0 : Fin d → K) r
  have hu : IsOpen U := isOpen_ball
  have : LocallyCompactSpace U := hu.locallyCompactSpace
  have hc : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have he : c.tube {1} r = (fun a => (c.param a).val) '' U := by
    ext x
    simp only [tube, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, mul_one,
      Set.mem_image, U, eq_comm]
  rw [he]
  exact hc.image_of_continuousOn (continuous_subtype_val.comp_continuousOn
    (c.continuousOn_param.mono (ball_subset_ball hr.le)))

theorem LocalRatio.eventually_isSigmaCompact [ProperSpace K]
    {S : Subgroup B} {T : Subgroup C} {M : B → Matrix (Fin n) (Fin n) K}
    {N : C → Matrix (Fin n) (Fin n) K} {mult : ℕ} {U : ℝ → Set B} {V : ℝ → Set C}
    {a : ℝ} (h : LocalRatio S T M N mult U V a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSigmaCompact (U r) ∧ IsSigmaCompact (V r) := by
  obtain ⟨_, c, e, -, -, rfl, rfl, -⟩ := h
  exact c.eventually_isSigmaCompact.and e.eventually_isSigmaCompact

variable {F : Type u} [Field F] [NumberField F] {s : Finset (Place F)}
  {H J : GroupScheme (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false in
theorem RatioAt.eventually_isSigmaCompact {S : Subgroup (AdelicGroupPoints F H)}
    {T : Subgroup (AdelicGroupPoints F J)} {ρ : MatrixRepresentation H (Fin n)}
    {τ : MatrixRepresentation J (Fin n)} {U V a p} (h : RatioAt S T ρ τ U V a p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSigmaCompact (U r) ∧ IsSigmaCompact (V r) := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    have : ProperSpace w.Completion := (ChartField.infinitePlace w).1
    exact LocalRatio.eventually_isSigmaCompact h
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    have : ProperSpace (FiniteCompletion F v) := (ChartField.finitePlace v).1
    exact LocalRatio.eventually_isSigmaCompact h

/-- Evaluate the ordered box product on the finite family of chosen coordinates. -/
def boxParam (s : Finset (Place F)) (D : Set B) (U : Place F → ℝ → Set B) (r : ℝ)
    (x : D × (∀ i : s, U i r)) : B := by
  classical
  exact x.1.val * (s.toList.map fun p => if h : p ∈ s then (x.2 ⟨p, h⟩).val else 1).prod

omit [TopologicalSpace B] [NumberField F] in
theorem range_boxParam (D : Set B) (U : Place F → ℝ → Set B) (r : ℝ) :
    Set.range (boxParam s D U r) = box s D U r := by
  classical
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.1.val, x.1.property, fun p => if h : p ∈ s then (x.2 ⟨p, h⟩).val else 1,
      fun p hp => ?_, rfl⟩
    simpa only [dite_eq_left hp] using (x.2 ⟨p, hp⟩).property
  · rintro ⟨b, hb, f, hf, rfl⟩
    refine ⟨(⟨b, hb⟩, fun i => ⟨f i, hf i i.property⟩), ?_⟩
    unfold boxParam
    refine congrArg (fun l : List B => b * l.prod) (List.map_congr_left fun p hp => ?_)
    simp only [dite_eq_left (Finset.mem_toList.mp hp)]

omit [NumberField F] in
theorem measurableSet_box [ContinuousMul B] [T2Space B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {D : Set B} (hD : IsCompact D) {U : Place F → ℝ → Set B} {r : ℝ}
    (hU : ∀ p ∈ s, IsSigmaCompact (U p r)) : MeasurableSet (box s D U r) := by
  classical
  have : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp hD.isSigmaCompact
  have : ∀ i : s, SigmaCompactSpace (U i r) := fun i =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (hU i i.property)
  have hc : Continuous (boxParam s D U r) := by
    unfold boxParam
    refine (continuous_subtype_val.comp continuous_fst).mul (continuous_list_prod _ ?_)
    intro p hp
    simp only [dite_eq_left (Finset.mem_toList.mp hp)]
    exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
  obtain ⟨V, hV, he⟩ := isSigmaCompact_range hc
  rw [← range_boxParam, ← he]
  exact MeasurableSet.iUnion fun i => (hV i).isClosed.measurableSet

end Langlands.Stabilization.TwistedElliptic.TraceDensity
