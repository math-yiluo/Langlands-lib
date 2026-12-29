import Langlands.Stabilization.StandardModel.SemisimpleCentralizerTorusStatement
import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Endoscopy.GeometricTransfer.KMatrixCentralizer

/-! # Self-centralizing tori of semisimple centralizers -/

open CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter MatrixClosure

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- A semisimple element of a connected complex algebraic matrix group lies in the
identity component of its own centralizer, for the classical topology. -/
theorem mem_connectedComponentIn_centralizer_of_semisimple {n : ℕ} {G : Subgroup (ComplexGL n)}
    (hG : Algebraic G) (hc : IsConnected (G : Set (ComplexGL n))) {s : ComplexGL n}
    (hs : s ∈ G) (hss : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    s ∈ connectedComponentIn {g | g ∈ G ∧ s * g = g * s} 1 := by
  have : ConnectedSpace (scheme G).X.left := connectedSpace_scheme hc
  obtain ⟨x, rfl⟩ := exists_pointMap_eq hG hs
  have hx := Geometric.semisimple_of_closed_matrix (rep G) (isClosedSubgroup_incl G) x hss
  obtain ⟨U, i, u, hi, hu⟩ := semisimplePointMaximalTorus ℂ (scheme G) x hx
  let S := pointsSubgroup (i ≫ incl G)
  have hS : IsMatrixTorus S := isMatrixTorus_pointsSubgroup hi.1 (i ≫ incl G)
  have he (y : base ⟶ U.toGrp.X) :
      ratMat n (y ≫ (i ≫ incl G).hom.hom) = pointMap G (y ≫ i.hom.hom) := by
    rw [pointMap_apply, Grp.comp_hom_hom, Category.assoc]
  have hxS : pointMap G x ∈ S := (mem_pointsSubgroup (i ≫ incl G)).mpr
    ⟨u, (he u).trans (congrArg (pointMap G) hu)⟩
  have hSG : S ≤ G := by
    intro g hg
    obtain ⟨y, rfl⟩ := (mem_pointsSubgroup (i ≫ incl G)).mp hg
    rw [he]
    exact pointMap_mem hG _
  have hSZ : (S : Set (ComplexGL n)) ⊆ {g | g ∈ G ∧ pointMap G x * g = g * pointMap G x} :=
    fun _ hg => ⟨hSG hg, Elliptic.DualRealization.IsMatrixTorus.mul_comm hS hxS hg⟩
  exact (isConnected_of_isMatrixTorus hS).isPreconnected.subset_connectedComponentIn
    S.one_mem hSZ hxS

/-- A torus equal to its centralizer in the identity component of the centralizer
of a semisimple element is equal to its centralizer in the ambient group. -/
theorem semisimpleCentralizerTorusCentralizer : SemisimpleCentralizerTorusCentralizerStatement := by
  intro n G hG hc s hs hss T hT hTH hself g hg hgt
  let Z : Set (ComplexGL n) := {x | x ∈ G ∧ s * x = x * s}
  have hTZ : (T : Set (ComplexGL n)) ⊆ Z := hTH.trans (connectedComponentIn_subset Z 1)
  have hsH := mem_connectedComponentIn_centralizer_of_semisimple hG hc hs hss
  have hsT := hself s hsH fun _ ht => (hTZ ht).2
  let C := G ⊓ Subgroup.centralizer (T : Set _)
  have hC : IsConnected (C : Set (ComplexGL n)) :=
    Endoscopy.GeometricTransfer.RealPhase.matrix_centralizer_connected hG hc hT
      (fun _ ht => (hTZ ht).1)
  have hCZ : (C : Set (ComplexGL n)) ⊆ Z := fun _ hx =>
    ⟨hx.1, Subgroup.mem_centralizer_iff.mp hx.2 s hsT⟩
  have hgC : g ∈ C := ⟨hg, Subgroup.mem_centralizer_iff.mpr fun t ht => (hgt t ht).symm⟩
  exact hself g (hC.isPreconnected.subset_connectedComponentIn C.one_mem hCZ hgC) hgt

end Langlands.Stabilization.StandardModel
