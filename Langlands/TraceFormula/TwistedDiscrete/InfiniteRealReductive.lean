import Langlands.TraceFormula.TwistedDiscrete.RealMatrixReductive
import Langlands.Global.AdelicWeilRestrictionArchimedean
import Langlands.Global.InfinitePlaceMatrixRealization
import Langlands.GroupScheme.AffineWeilTensorPointTopology
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.GroupScheme.MatrixRepresentationPolynomialImage

/-! # A real reductive realization of the archimedean group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj TensorProduct Matrix
open Langlands.Global Langlands.Global.AdelicWeilRestriction Langlands.GroupScheme
open Langlands.RealReductive

namespace Langlands.TraceFormula.TwistedDiscrete.MatrixRealization

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "W" => AffineWeil.groupScheme ℚ F G
local notation "A" => F ⊗[ℚ] ℝ
local notation "P" => InfiniteAdeleRing F

private local instance restrictedTopology : TopologicalSpace ((W).affinePoints (CommAlgCat.of ℚ ℝ)) :=
  (W).affinePointsTopologicalSpace (CommAlgCat.of ℚ ℝ)

private def infiniteWeilHomeomorph :
    (W).affinePoints (CommAlgCat.of ℚ ℝ) ≃ₜ* InfiniteAdelicGroupPoints F G := by
  let e := realTensorEquiv F
  let : TopologicalSpace A := TopologicalSpace.induced e inferInstance
  let eTop : A ≃ₜ P := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  let : T2Space P := inferInstanceAs (T2Space ((v : NumberField.InfinitePlace F) → v.Completion))
  let : LocallyCompactSpace P := inferInstanceAs (LocallyCompactSpace ((v : NumberField.InfinitePlace F) → v.Completion))
  let : T2Space A := eTop.symm.t2Space
  let : LocallyCompactSpace A := eTop.locallyCompactSpace_iff.mpr inferInstance
  let : IsTopologicalRing A :=
    IsTopologicalSemiring.toIsTopologicalRing
      { toContinuousAdd := continuousAdd_induced e.toRingHom
        toContinuousMul := continuousMul_induced e.toRingHom }
  have hTensor (b : F) : Continuous (fun t : ℝ => b ⊗ₜ[ℚ] t) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : ℝ => e (b ⊗ₜ[ℚ] t))
    refine continuous_pi fun v => ?_
    simp only [e, realTensorEquiv_tmul]
    exact continuous_const.mul (PositiveRealIdeles.continuous_realEmbedding F v)
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F A)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of F A)
  let ePoints : G.affinePoints (CommAlgCat.of F A) ≃ₜ* InfiniteAdelicGroupPoints F G :=
    { toMulEquiv := (G.affinePointFunctor.mapIso (CommAlgCat.isoMk e)).groupIsoToMulEquiv
      continuous_toFun := G.continuous_affinePointMap (CommAlgCat.ofHom e.toAlgHom) eTop.continuous
      continuous_invFun := G.continuous_affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) eTop.symm.continuous }
  exact (AffineWeil.tensorPointsHomeomorph ℚ F ℝ G hTensor).trans ePoints

/-- The actual archimedean point group of a connected reductive group over a number field
admits a real reductive structure in a finite-dimensional real matrix algebra. -/
theorem infinite_realReductiveGroup (hG : IsConnectedReductive G) :
    ∃ n : ℕ, Nonempty (RealReductiveGroup
      (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) (InfiniteAdelicGroupPoints F G)) := by
  have hW : IsConnectedReductive W := AffineWeil.isConnectedReductive_restriction ℚ F G hG
  let U := (GroupScheme.baseChange (Spec.algebraMap ℚ ℝ)).obj W
  have hU : IsConnectedReductive U := connectedReductiveFieldExtensionStatement ℚ ℝ W hW
  let : IsAffineHom U.X.hom := hU.isAffineHom
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  let : TopologicalSpace (U.affinePoints (CommAlgCat.of ℝ ℝ)) :=
    U.affinePointsTopologicalSpace (CommAlgCat.of ℝ ℝ)
  let e : InfiniteAdelicGroupPoints F G ≃ₜ* U.affinePoints (CommAlgCat.of ℝ ℝ) :=
    (infiniteWeilHomeomorph F G).symm.trans (affinePointsBaseChangeContinuousMulEquiv ℚ ℝ ℝ W)
  obtain ⟨n, ρ, hρ, hstar⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement.{0} ℝ U hU
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let r := ρ.affineMatrix (CommAlgCat.of ℝ ℝ)
  have hemb : IsClosedEmbedding r := ρ.isClosedEmbedding_affineMatrix _ hρ
  have hrange : (r.comp e.toMonoidHom).range = r.range := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := e.surjective x
      exact ⟨y,rfl⟩
  refine ⟨n, nonempty_realReductiveGroup (r.comp e.toMonoidHom)
    (hemb.isEmbedding.comp e.toHomeomorph.isEmbedding) ?_ ?_⟩
  · rw [hrange]
    exact ρ.affineMatrix_range_isPolynomiallyDefined ℝ
  · rw [hrange]
    exact hstar

end Langlands.TraceFormula.TwistedDiscrete.MatrixRealization
