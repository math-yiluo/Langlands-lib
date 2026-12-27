import Langlands.Stabilization.StandardModel.MatrixSubtorusCentralizerStatement
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.Stabilization.Elliptic.DualModel.Connected

/-! # Full centralizers of charted matrix tori -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient

namespace MatrixCentralizer

local notation "CBase" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {G M : GroupScheme CBase} {S : CommGroupScheme CBase}

/-- Compute the matrix image from the values of the centralizer functor at the base. -/
theorem image (ρ : MatrixRepresentation G (Fin n)) (H T : Subgroup (ComplexGL n))
    (i : S.toGrp ⟶ G) (hr : ρ.rationalMatrix.range = H)
    (hc : ∀ x : rationalPoints G, x ∈ centralizerPoints i ↔
      ρ.rationalMatrix x ∈ Subgroup.centralizer (T : Set _))
    ⦃M : GroupScheme CBase⦄ (j : M ⟶ G) (hj : SubgroupFunctor.range j = torusCentralizer i) :
    (ρ.restrict j).rationalMatrix.range = H ⊓ Subgroup.centralizer (T : Set _) := by
  have he : (SubgroupFunctor.range j).carrier (Over.mk (𝟙 CBase)) = centralizerPoints i := by
    rw [hj,torusCentralizer_carrier_base]
  rw [← hr]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict]
    refine ⟨⟨_,rfl⟩,(hc _).mp ?_⟩
    rw [← he]
    exact SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    have h := (hc y).mpr hy
    rw [← he,SubgroupFunctor.mem_range] at h
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,MatrixRepresentation.rationalMatrix_restrict _ _ _⟩

theorem connected (hM : IsConnectedReductive M) (ρ : MatrixRepresentation M (Fin n)) :
    neutral ρ.rationalMatrix.range = ρ.rationalMatrix.range := by
  have := hM.smooth
  have := hM.isAffineHom
  have := hM.connectedSpace
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : ConnectedSpace ρ.rationalMatrix.range := isConnected_iff_connectedSpace.mp
    (Elliptic.DualModelConstruction.isConnected_range_rationalMatrix ρ)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change _ ∈ connectedComponent (1 : ρ.rationalMatrix.range)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end MatrixCentralizer

theorem matrixSubtorusCentralizer : MatrixSubtorusCentralizerStatement := by
  rintro hm n H T hr hh ⟨c⟩ hl
  obtain ⟨G,ρ,hG,_,hρ,h⟩ := hm H hr hh
  obtain ⟨S,i,hS,_,hm',hp,e,_,he,_⟩ := h T c hl
  have hi := MatrixCentralizer.image ρ H T i hρ (fun x => (hp x).2)
  constructor
  · obtain ⟨M,j,hj,_⟩ := fieldCentralizerRepresentability ℂ S G hS.isAffineHom i
    rw [← hi j hj.2]
    exact MatrixCentralizer.connected (splitTorusCentralizerReductive ℂ G hG S i hS M j hj) _
  · intro hmax
    rw [← hi i (maximalTorusCentralizer ℂ G hG S i (hm' hmax)).symm]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [MatrixRepresentation.rationalMatrix_restrict]
      have hx : ρ.rationalMatrix (e z ≫ i.hom.hom) = (c.coord z).val := he z
      rw [hx]
      exact (c.coord z).property
    · intro hx
      obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
      exact ⟨e z,(MatrixRepresentation.rationalMatrix_restrict _ _ _).trans
        ((he z).trans (congrArg Subtype.val hz))⟩

end Langlands.Stabilization.StandardModel
