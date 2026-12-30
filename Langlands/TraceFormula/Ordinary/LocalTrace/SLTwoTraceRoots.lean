import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Set.Card

/-! # Fibers of the trace on the split torus of SL₂ -/

noncomputable section

open Matrix MeasureTheory Set

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]

/-- Trace of the diagonal matrix with nonzero first entry `u`, extended at zero. -/
def fieldTrace (u : F) : F := u + u⁻¹

/-- The nonzero eigenvalues distinct from their reciprocals. -/
def regularEigenvalues (F : Type*) [NontriviallyNormedField F] : Set F :=
  {u | u ≠ 0 ∧ u ≠ u⁻¹}

/-- The characteristic polynomial of determinant one has a root in the field. -/
def splitTraces (F : Type*) [NontriviallyNormedField F] : Set F :=
  {z | ∃ u : F, u ^ 2 - z * u + 1 = 0}

theorem mem_splitTraces_iff (z : F) : z ∈ splitTraces F ↔ ∃ u ≠ 0, fieldTrace u = z := by
  constructor
  · rintro ⟨u,he⟩
    have hu : u ≠ 0 := by rintro rfl; simp at he
    refine ⟨u,hu, mul_right_cancel₀ hu ?_⟩
    rw [fieldTrace, add_mul, inv_mul_cancel₀ hu]
    linear_combination he
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u,?_⟩
    rw [fieldTrace, add_mul, inv_mul_cancel₀ hu]
    ring

theorem notMem_ellipticSet_iff_trace (g : SpecialLinearGroup (Fin 2) F) :
    g ∉ ellipticSet F ↔ Matrix.trace g.val ∈ splitTraces F := by
  simp [ellipticSet, splitTraces]

theorem regularEigenvalues_eq (F : Type*) [NontriviallyNormedField F] :
    regularEigenvalues F = ({0,1,-1} : Set F)ᶜ := by
  ext u
  by_cases hu : u = 0
  · simp [hu, regularEigenvalues]
  have he : u = u⁻¹ ↔ u ^ 2 = 1 := by
    constructor
    · intro h
      rw [sq]
      exact (congrArg (· * u) h).trans (inv_mul_cancel₀ hu)
    · intro h
      apply mul_right_cancel₀ hu
      rw [inv_mul_cancel₀ hu, ← sq, h]
  simp [regularEigenvalues, hu, he, sq_eq_one_iff]

theorem isOpen_regularEigenvalues : IsOpen (regularEigenvalues F) := by
  rw [regularEigenvalues_eq]
  exact (((Set.finite_singleton (-1 : F)).insert 1).insert 0).isClosed.isOpen_compl

theorem card_fieldTrace_fiber (z : F) (hz : z ∈ fieldTrace '' regularEigenvalues F) :
    Nat.card {v : F // v ∈ regularEigenvalues F ∧ fieldTrace v = z} = 2 := by
  obtain ⟨u,⟨hu,hne⟩,rfl⟩ := hz
  have he : {v : F | v ∈ regularEigenvalues F ∧ fieldTrace v = fieldTrace u} = {u,u⁻¹} := by
    ext v
    constructor
    · rintro ⟨⟨hv,_⟩,h⟩
      have hh := congrArg (· * v) h
      simp only [fieldTrace, add_mul, inv_mul_cancel₀ hv] at hh
      have hm : (v-u)*(v-u⁻¹) = 0 := by
        linear_combination hh + (mul_inv_cancel₀ hu)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero] using hm
    · rintro (rfl | hv)
      · exact ⟨⟨hu,hne⟩,rfl⟩
      · change v = u⁻¹ at hv
        rw [hv]
        simp [regularEigenvalues, fieldTrace, hu, Ne.symm hne, add_comm]
  change {v : F | v ∈ regularEigenvalues F ∧ fieldTrace v = fieldTrace u}.ncard = 2
  rw [he, Set.ncard_pair hne]

theorem ae_fieldTrace_image [MeasurableSpace F] (μ : Measure F) [NullSingletonClass μ] :
    fieldTrace '' regularEigenvalues F =ᵐ[μ] splitTraces F := by
  have h₂ : ∀ᵐ z ∂μ, z ≠ (2 : F) := by simp [ae_iff]
  have hm : ∀ᵐ z ∂μ, z ≠ (-2 : F) := by simp [ae_iff]
  filter_upwards [h₂,hm] with z hz hz'
  apply propext
  rw [mem_splitTraces_iff]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu.1,h⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u,?_,rfl⟩
    rw [regularEigenvalues_eq]
    intro hbad
    rcases hbad with (h|h|h)
    · exact hu h
    · rw [h] at hz
      exact hz (by simp [fieldTrace, one_add_one_eq_two])
    · change u = -1 at h
      rw [h] at hz'
      exact hz' (by simp [fieldTrace]; ring)

theorem fieldTrace_hasStrictDerivAt {u : F} (hu : u ≠ 0) :
    HasStrictDerivAt fieldTrace ((u-u⁻¹)*u⁻¹) u := by
  have h := HasStrictDerivAt.add (hasStrictDerivAt_id u) (hasStrictDerivAt_inv hu)
  rw [show (u-u⁻¹)*u⁻¹ = 1 + -(u ^ 2)⁻¹ by rw [sub_mul, mul_inv_cancel₀ hu, ← sq, inv_pow]; ring]
  exact h

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
