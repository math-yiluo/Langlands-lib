import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalSchwartz

/-! # Haar integration on the central quotient of the diagonal Levi -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (π : Uniformizer F) (Z : Subgroup (normOne F))

local notation "M" => (diagonal F ⧸ π.central Z)
local notation "Q" => (normOne F ⧸ Z)
local notation "N" => (Unit → ℤ)

/-- Map the compact quotient to a single order slice of the diagonal quotient. -/
def classPoint (n : N) (q : Q) : M := QuotientGroup.mk (π.point (n ()) q.out)

theorem classPoint_mk (n : N) (u : normOne F) :
    π.classPoint Z n (QuotientGroup.mk u) = QuotientGroup.mk (π.point (n ()) u) := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul Z u
  unfold classPoint
  rw [hc, ← add_zero (n ()), π.point_mul, QuotientGroup.mk_mul]
  have hz : (QuotientGroup.mk (π.point 0 c.val) : M) = 1 :=
    QuotientGroup.eq_one_iff _ |>.mpr (π.includeCentral Z c).property
  rw [hz, mul_one, add_zero]

theorem continuous_classPoint (n : N) : Continuous (π.classPoint Z n) := by
  rw [(QuotientGroup.isQuotientMap_mk Z).continuous_iff]
  simp only [Function.comp_def, π.classPoint_mk]
  exact QuotientGroup.continuous_mk.comp (π.continuous_point _)

theorem classPoint_mul (n m : N) (q r : Q) :
    π.classPoint Z (n + m) (q * r) = π.classPoint Z n q * π.classPoint Z m r := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective r
  rw [← QuotientGroup.mk_mul, π.classPoint_mk, π.classPoint_mk, π.classPoint_mk,
    Pi.add_apply, π.point_mul, QuotientGroup.mk_mul]

theorem classPoint_surjective (x : M) : ∃ n q, π.classPoint Z n q = x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, u, rfl⟩ := π.point_surjective y
  exact ⟨fun _ => n, QuotientGroup.mk u, π.classPoint_mk Z _ _⟩

/-- Integer order on the central quotient. -/
def classOrder (x : M) : N := fun _ => (π.diagonalSplit.symm x.out).1.toAdd

theorem classOrder_mk (x : diagonal F) :
    π.classOrder Z (QuotientGroup.mk x) = fun _ => (π.diagonalSplit.symm x).1.toAdd := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (π.central Z) x
  obtain ⟨u, _, hu⟩ := c.property
  change π.point 0 u = c.val at hu
  unfold classOrder
  rw [hc, ← hu, map_mul, point, ContinuousMulEquiv.symm_apply_apply, Prod.fst_mul]
  simp

theorem continuous_classOrder : Continuous (π.classOrder Z) := by
  rw [(QuotientGroup.isQuotientMap_mk (π.central Z)).continuous_iff]
  simp only [Function.comp_def, π.classOrder_mk]
  exact (continuous_of_discreteTopology (f := fun n : Multiplicative ℤ =>
    fun _ : Unit => n.toAdd)).comp π.diagonalSplit.symm.continuous.fst

theorem classOrder_point (n : N) (q : Q) :
    π.classOrder Z (π.classPoint Z n q) = n := by
  rw [classPoint, π.classOrder_mk, point, ContinuousMulEquiv.symm_apply_apply]
  funext i
  cases i
  rfl

theorem order_fibre (n : N) :
    π.classOrder Z ⁻¹' {n} = Set.range (π.classPoint Z n) := by
  ext x
  constructor
  · obtain ⟨m, q, rfl⟩ := π.classPoint_surjective Z x
    simp only [Set.mem_preimage, π.classOrder_point, Set.mem_singleton_iff]
    rintro rfl
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact π.classOrder_point Z n q

variable [MeasurableSpace (normOne F ⧸ Z)] [MeasurableSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z))

/-- Counting measure in the order coordinate and `μ` on every compact slice. -/
def diagonalMeasure : Measure M := Measure.sum fun n => μ.map (π.classPoint Z n)

variable [BorelSpace (normOne F ⧸ Z)] [BorelSpace (diagonal F ⧸ π.central Z)]

theorem measure_apply {A : Set M} (hA : MeasurableSet A) :
    π.diagonalMeasure Z μ A = ∑' n, μ (π.classPoint Z n ⁻¹' A) := by
  rw [diagonalMeasure, Measure.sum_apply _ hA]
  exact tsum_congr fun n => Measure.map_apply (π.continuous_classPoint Z n).measurable hA

instance [μ.IsMulLeftInvariant] : (π.diagonalMeasure Z μ).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).mp ?_
  intro x A hA
  obtain ⟨m, q, rfl⟩ := π.classPoint_surjective Z x
  rw [π.measure_apply Z μ (hA.preimage (measurable_const_mul _)), π.measure_apply Z μ hA]
  conv_rhs => rw [← (Equiv.addLeft m).tsum_eq]
  apply tsum_congr
  intro n
  change μ ((fun r => π.classPoint Z m q * π.classPoint Z n r) ⁻¹' A) =
    μ (π.classPoint Z (m + n) ⁻¹' A)
  simp_rw [← π.classPoint_mul]
  exact measure_preimage_mul μ q (π.classPoint Z (m + n) ⁻¹' A)

variable [IsProbabilityMeasure μ]

theorem measure_order_fibre (n : N) :
    π.diagonalMeasure Z μ (π.classOrder Z ⁻¹' {n}) = 1 := by
  rw [π.measure_apply Z μ ((isOpen_discrete _).measurableSet.preimage
    (π.continuous_classOrder Z).measurable)]
  rw [tsum_eq_single n]
  · simp [Set.preimage, π.classOrder_point]
  · intro m hm
    simp [Set.preimage, π.classOrder_point, hm]

instance : IsFiniteMeasureOnCompacts (π.diagonalMeasure Z μ) := by
  constructor
  intro K hK
  have hfin := (hK.image (π.continuous_classOrder Z)).finite_of_discrete
  have hs : K ⊆ ⋃ n ∈ π.classOrder Z '' K, π.classOrder Z ⁻¹' {n} :=
    fun x hx => Set.mem_biUnion (Set.mem_image_of_mem _ hx) rfl
  refine (measure_mono hs).trans_lt ?_
  rw [← hfin.coe_toFinset]
  refine (measure_biUnion_finset_le _ _).trans_lt ?_
  simp [π.measure_order_fibre]

instance [LocallyCompactSpace F] [μ.IsMulLeftInvariant] : (π.diagonalMeasure Z μ).IsHaarMeasure := by
  have hp : (π.diagonalMeasure Z μ).IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (π.classOrder Z ⁻¹' {0})
      (by rw [π.order_fibre]; exact isCompact_range (π.continuous_classPoint Z _))
      (by rw [π.measure_order_fibre]; exact one_ne_zero)
  exact ⟨⟩

omit [IsProbabilityMeasure μ] in
theorem integrate_slices (φ : M → ℂ) (hφ : Continuous φ)
    (hi : ∀ n, Integrable (fun q => φ (π.classPoint Z n q)) μ)
    (hs : Summable fun n => ∫ q, ‖φ (π.classPoint Z n q)‖ ∂μ) :
    Integrable φ (π.diagonalMeasure Z μ) ∧
    HasSum (fun n => ∫ q, φ (π.classPoint Z n q) ∂μ) (∫ x, φ x ∂π.diagonalMeasure Z μ) := by
  have h : Integrable φ (π.diagonalMeasure Z μ) := by
    refine integrable_sum_measure (fun n => (integrable_map_measure hφ.aestronglyMeasurable
      (π.continuous_classPoint Z n).measurable.aemeasurable).mpr (hi n)) ?_
    exact hs.congr fun n => (integral_map (π.continuous_classPoint Z n).measurable.aemeasurable
      hφ.norm.aestronglyMeasurable).symm
  refine ⟨h, ?_⟩
  unfold diagonalMeasure at h
  exact (hasSum_integral_measure h).congr_fun fun n =>
    (integral_map (π.continuous_classPoint Z n).measurable.aemeasurable hφ.aestronglyMeasurable).symm

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
