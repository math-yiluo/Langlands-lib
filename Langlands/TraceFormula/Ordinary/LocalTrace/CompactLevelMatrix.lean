import Langlands.TraceFormula.Ordinary.CentralTest
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Finite matrices for kernels on a compact open subgroup -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarishChandraSchwartz
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.CompactLevel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K U : CompactOpenSubgroup G)

/-- Label the right coset `U x` by the left coset of the inverse. -/
def label (x : G) : G ⧸ U.toSubgroup := QuotientGroup.mk x⁻¹

theorem continuous_label : Continuous (label U) := QuotientGroup.continuous_mk.comp continuous_inv

omit [IsTopologicalGroup G] in
theorem label_eq_iff (x y : G) : label U x = label U y ↔ x * y⁻¹ ∈ U.toSubgroup := by
  rw [label, label, QuotientGroup.eq, inv_inv]

/-- The finite set of level cosets meeting the compact domain. -/
abbrev Index := ↥(label U '' (K.1 : Set G))

instance indexFintype : Fintype (Index K U) := by
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr U.1.isOpen
  exact (K.2.image (continuous_label U)).finite_of_discrete.fintype

variable {K U}

def rep (i : Index K U) : G := i.property.choose

omit [IsTopologicalGroup G] in
theorem rep_mem (i : Index K U) : rep i ∈ K.1 := i.property.choose_spec.1

omit [IsTopologicalGroup G] in
@[simp] theorem label_rep (i : Index K U) : label U (rep i) = i.val := i.property.choose_spec.2

variable [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [IsFiniteMeasureOnCompacts dg]

/-- Mass of the part of a coset inside the compact domain. -/
def mass (i : Index K U) : ℝ := (dg.restrict (K.1 : Set G)).real {x | label U x = i.val}

theorem integral_eq_sum (K U : CompactOpenSubgroup G) {f : G → ℂ}
    (hf : ∀ x y, label U x = label U y → f x = f y) :
    (∫ x in (K.1 : Set G), f x ∂dg) = ∑ i : Index K U, (mass dg i : ℂ) * f (rep i) := by
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr U.1.isOpen
  let μ := dg.restrict (K.1 : Set G)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact K.2.measure_lt_top⟩
  let s := fun i : Index K U => {x : G | label U x = i.val}
  have hs (i : Index K U) : MeasurableSet (s i) :=
    (isClosed_singleton.preimage (continuous_label U)).measurableSet
  let g := fun i : Index K U => (s i).indicator (fun _ => f (rep i))
  have he : f =ᵐ[μ] fun x => ∑ i, g i x := by
    filter_upwards [ae_restrict_mem K.1.isOpen.measurableSet] with x hx
    let j : Index K U := ⟨label U x, x, hx, rfl⟩
    rw [Finset.sum_eq_single j]
    · change f x = (s j).indicator _ x
      rw [Set.indicator_of_mem (show x ∈ s j from rfl)]
      exact hf _ _ (label_rep j).symm
    · intro i _ hij
      exact Set.indicator_of_notMem (show x ∉ s i from fun h => hij (Subtype.ext h.symm)) _
    · simp
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hs i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hs i), setIntegral_const, Complex.real_smul]
  rfl

/-- A kernel on the compact domain, with column weights from the integration measure. -/
def matrix (K U : CompactOpenSubgroup G) (A : G → G → ℂ) : Matrix (Index K U) (Index K U) ℂ :=
  Matrix.of fun i j => (mass dg j : ℂ) * A (rep i) (rep j)

theorem mulVec_matrix (K U : CompactOpenSubgroup G) {A : G → G → ℂ}
    (hA : ∀ x y y', label U y = label U y' → A x y = A x y')
    {v : G → ℂ} (hv : ∀ x y, label U x = label U y → v x = v y) (i : Index K U) :
    (matrix dg K U A).mulVec (fun j => v (rep j)) i =
      ∫ y in (K.1 : Set G), A (rep i) y * v y ∂dg := by
  rw [integral_eq_sum dg K U (fun x y h => congrArg₂ (· * ·) (hA _ x y h) (hv x y h))]
  simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply, mul_assoc]

theorem trace_matrix (K U : CompactOpenSubgroup G) {A : G → G → ℂ}
    (hA : ∀ x y, label U x = label U y → A x x = A y y) :
    (matrix dg K U A).trace = ∫ x in (K.1 : Set G), A x x ∂dg := by
  rw [integral_eq_sum dg K U hA]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.CompactLevel
