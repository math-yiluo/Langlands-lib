import Langlands.Representation.Archimedean.GardingFunctionals
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Positive symmetric smooth tests on prescribed compact sets -/

noncomputable section

open Set Langlands.Archimedean
open scoped Manifold ContDiff

namespace Langlands.TraceFormula

variable (Model : Type*) [NormedAddCommGroup Model] [NormedSpace ℝ Model]
  (GroupType : Type*) [Group GroupType] [TopologicalSpace GroupType]
  [ChartedSpace Model GroupType]

/-- On a smooth real Lie group, an inversion-symmetric, real, nonnegative
compact smooth test can be chosen positive at one and on a given compact set. -/
def PositiveSymmetricSmoothKernelStatement : Prop :=
  ∀ [FiniteDimensional ℝ Model] [IsTopologicalGroup GroupType]
    [LieGroup 𝓘(ℝ, Model) ∞ GroupType] [T2Space GroupType]
    [LocallyCompactSpace GroupType] [SigmaCompactSpace GroupType],
  ∀ (target : Set GroupType), IsCompact target →
    ∃ test : smoothCompactKernels Model GroupType,
      (∀ point, 0 ≤ (test.val point).re ∧ (test.val point).im = 0) ∧
      (∀ point, test.val point⁻¹ = test.val point) ∧
      0 < (test.val 1).re ∧
      (∀ point ∈ target, 0 < (test.val point).re)

theorem positiveSymmetricSmoothKernel : PositiveSymmetricSmoothKernelStatement Model GroupType := by
  intro _ _ _ _ _ _ target hTarget
  obtain ⟨neighborhood, hNeighborhood, hContains⟩ := exists_compact_superset (hTarget.insert 1)
  obtain ⟨bump, hBumpSupport, hSmooth, hNonnegative⟩ := isOpen_interior.exists_contMDiff_support_eq
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, Model) (s := interior neighborhood)
  have hCompact : HasCompactSupport bump :=
    hNeighborhood.of_isClosed_subset (isClosed_tsupport bump)
      (closure_minimal (hBumpSupport ▸ interior_subset) hNeighborhood.isClosed)
  have hPositive (point : GroupType) (hPoint : point ∈ insert 1 target) : 0 < bump point := by
    have hIn := hContains hPoint
    rw [← hBumpSupport] at hIn
    exact lt_of_le_of_ne (hNonnegative point) hIn.symm
  let symmBump : GroupType → ℝ := fun point => bump point + bump point⁻¹
  have hSymmSmooth : ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℝ) ∞ symmBump :=
    hSmooth.add (hSmooth.comp (contMDiff_inv 𝓘(ℝ, Model) ∞))
  have hSymmCompact : HasCompactSupport symmBump :=
    hCompact.add (hCompact.comp_homeomorph (Homeomorph.inv GroupType))
  let test : smoothCompactKernels Model GroupType :=
    ⟨fun point => Complex.ofReal (symmBump point),
      ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hSymmSmooth,
        hSymmCompact.comp_left Complex.ofReal_zero⟩⟩
  have hTestPositive (point : GroupType) (hPoint : point ∈ insert 1 target) : 0 < (test.val point).re :=
    add_pos_of_pos_of_nonneg (hPositive point hPoint) (hNonnegative _)
  refine ⟨test, fun point => ⟨add_nonneg (hNonnegative _) (hNonnegative _), rfl⟩, ?_,
    hTestPositive 1 (mem_insert _ _), fun point hPoint => hTestPositive point (mem_insert_of_mem _ hPoint)⟩
  intro point
  change Complex.ofReal (symmBump point⁻¹) = Complex.ofReal (symmBump point)
  simp only [symmBump, inv_inv, add_comm (bump point⁻¹) (bump point)]

end Langlands.TraceFormula
