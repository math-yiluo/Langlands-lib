import Langlands.TraceFormula.TwistedDiscrete.ComponentTangent
import Langlands.TraceFormula.TwistedDiscrete.InfiniteRealReductive
import Langlands.Global.InfiniteAdelicGroupManifold
import Langlands.Global.InfinitePlaceRealizationSmooth

/-! # Smooth homomorphisms into the archimedean adelic group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix Matrix.Norms.Operator
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup Langlands.LinearLieGroup

namespace Langlands.TraceFormula.TwistedDiscrete.MatrixRealization

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

private theorem smooth_entry {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [ChartedSpace P M] [LieGroup 𝓘(ℝ,P) ∞ M]
    (f : M →* Aˣ) (hf : Continuous f) (L : A →ₗ[ℝ] B) :
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,B) ∞ (fun g => L (f g).val) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : CompleteSpace A := FiniteDimensional.complete ℝ _
  have hm := finiteDimensionalUnitHomSmooth P M A Measure.haar f hf
  exact L.toContinuousLinearMap.contDiff.contMDiff.comp (Units.contMDiff_val.comp hm)

private theorem contMDiff_matrix_entries {k : Type*} [RCLike k] {n : ℕ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [ChartedSpace P M] [LieGroup 𝓘(ℝ,P) ∞ M]
    (f : M →* GL (Fin n) k) (hf : Continuous f) (i j : Fin n) :
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,k) ∞ (fun g => (f g).val i j) := by
  let L : Matrix (Fin n) (Fin n) k →ₗ[ℝ] k :=
    { toFun := fun a => a i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact smooth_entry f hf L

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d : ℕ}

/-- Automatic smoothness into the archimedean group for the placewise atlas. -/
theorem contMDiff_toInfinite (hG : IsConnectedReductive G) (hs : SmoothOfRelativeDimension d G.X.hom)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [ChartedSpace P M] [LieGroup 𝓘(ℝ,P) ∞ M]
    (j : M →* InfiniteAdelicGroupPoints F G) (hj : Continuous j) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,smoothModel F d) ∞ j := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.smoothChartedSpace F G v hs
  let := smoothChartedSpace F G hs
  refine (contMDiff_iff_places F G 𝓘(ℝ,P) hs j).mpr fun v => ?_
  let B := InfinitePlaceGroupPoints.completionBaseChange F G v
  have hB := InfinitePlaceGroupPoints.isConnectedReductive_completionBaseChange F G hG v
  obtain ⟨n,ρ,hρ,_⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement v.Completion B hB
  let := B.affinePointsTopologicalSpace (CommAlgCat.of v.Completion v.Completion)
  let r := InfinitePlaceGroupPoints.realizationMatrix F G v ρ
  have hr : Continuous r := ((ρ.isClosedEmbedding_affineMatrix (CommAlgCat.of v.Completion v.Completion) hρ).continuous.comp
    (InfinitePlaceGroupPoints.completionBaseChangeHomeomorph F G v).continuous)
  let f := r.comp ((atPlace F G v).toMonoidHom.comp j)
  have hf : Continuous f := hr.comp ((atPlace F G v).continuous.comp hj)
  refine (InfinitePlaceGroupPoints.contMDiff_iff_realizationMatrix F G v 𝓘(ℝ,P) hs ρ hρ _).mpr
    fun i k => ?_
  exact contMDiff_matrix_entries f hf i k

end Langlands.TraceFormula.TwistedDiscrete.MatrixRealization
