import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # Lie algebra of the identity component in exponential coordinates -/

noncomputable section

open MeasureTheory Langlands.LinearLieGroup Langlands.Geometry.Manifold Langlands.RealReductive
open Langlands.RealReductive.RealReductiveGroup
open scoped ContDiff Manifold Topology

namespace Langlands.TraceFormula.TwistedDiscrete.MatrixRealization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section LocalInverse

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace P M]
  {N : Type*} [Group N] [TopologicalSpace N] [ChartedSpace Q N]

local notation "I" => 𝓘(ℝ,P)
local notation "J" => 𝓘(ℝ,Q)

private theorem tangent_bijective (j : M →* N) (hj : ContMDiff I J ∞ j)
    (r : N → M) (hr : ContMDiffAt J I ∞ r 1) (hl : Function.LeftInverse r j)
    (he : (j ∘ r) =ᶠ[𝓝 1] id) : Function.Bijective (groupHomTangent I J j) := by
  have hr1 : r 1 = 1 := by simpa using hl 1
  have hj' := hj.mdifferentiableAt (x := 1) (by simp)
  have hr' := hr.mdifferentiableAt (by simp)
  have left : Function.LeftInverse (mfderiv J I r 1) (groupHomTangent I J j) := by
    intro x
    have h := mfderiv_comp_apply_of_eq (1 : M) hr' hj' (map_one j) x
    rw [show r ∘ j = id from funext hl, mfderiv_id] at h
    exact h.symm
  have right : Function.RightInverse (mfderiv J I r 1) (groupHomTangent I J j) := by
    intro x
    have h := mfderiv_comp_apply_of_eq (1 : N) hj' hr' hr1 x
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  exact ⟨left.injective,right.surjective⟩

end LocalInverse

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [ChartedSpace P G] [LieGroup 𝓘(ℝ,P) ∞ G] [T2Space G]
  [LocallyCompactSpace G]

local notation "S" => R.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "j" => Subgroup.subtype H

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace (S).lieAlgebra H := (S).expChartedSpace
private local instance : LieGroup 𝓘(ℝ,(S).lieAlgebra) ∞ H := (S).lieGroup ∞

local notation "I" => 𝓘(ℝ,P)
local notation "J" => 𝓘(ℝ,R.identityComponent.lieAlgebra)

/-- A smooth inclusion from the identity component in the exponential atlas induces an
isomorphism on Lie algebras. The ambient Lie structure need only give the same topology. -/
theorem component_tangent_bijective (hj : ContMDiff J I ∞ j) :
    Function.Bijective (groupHomTangent J I j) := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have ht := finiteDimensionalUnitHomSmooth P G 𝔸 Measure.haar R.toUnits R.isEmbedding.continuous
  let r : G → H := fun g => if h : g ∈ H then ⟨g,h⟩ else 1
  have hl : Function.LeftInverse r j := by
    intro x
    simp [r,x.property]
  have he : (j ∘ r) =ᶠ[𝓝 1] id := by
    filter_upwards [R.isOpen_connectedComponentOfOne.mem_nhds (H).one_mem] with g hg
    change g ∈ H at hg
    simp [r,hg]
  refine tangent_bijective j hj r ?_ hl he
  let := (S).rangeChartedSpace
  have hval : ContMDiffAt I 𝓘(ℝ,𝔸) ∞ (fun g => ((S).toUnits (r g)).val) 1 := by
    refine ((Units.contMDiff_val.comp ht) 1).congr_of_eventuallyEq ?_
    exact he.mono fun g hg => congrArg (fun x => (R.toUnits x).val) hg
  have hrr : ContMDiffAt I J ∞ ((S).rangeEquiv ∘ r) 1 :=
    (S).isExpLieAlgebra.contMDiffAt_of_val hval
  have h := ((S).contMDiff_rangeEquiv_and_symm ∞).2.contMDiffAt.comp 1 hrr
  rwa [show (S).rangeEquiv.symm ∘ ((S).rangeEquiv ∘ r) = r from
    funext fun g => (S).rangeEquiv.symm_apply_apply (r g)] at h

end Langlands.TraceFormula.TwistedDiscrete.MatrixRealization
