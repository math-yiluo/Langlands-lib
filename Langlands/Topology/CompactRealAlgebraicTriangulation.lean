import Langlands.Topology.FiniteSimplicialOpenStars
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Finite triangulation of compact real algebraic sets -/

noncomputable section

open TopologicalSpace Topology

set_option autoImplicit false

namespace Langlands.Topology

/-- A finite triangulation of the specified topological space, with the geometric
realization in barycentric coordinates. -/
structure FiniteTriangulation (X : Type*) [TopologicalSpace X] where
  vertices : ℕ
  complex : AbstractSimplicialComplex (Fin vertices)
  homeomorph : complex.FiniteRealization ≃ₜ X

namespace FiniteTriangulation

variable {X : Type*} [TopologicalSpace X] (T : FiniteTriangulation X)

/-- The vertex star on the space itself. -/
def vertexOpenStar (v : Fin T.vertices) : Opens X where
  carrier := T.homeomorph.symm ⁻¹' (T.complex.vertexOpenStar v : Set T.complex.FiniteRealization)
  is_open' := (T.complex.vertexOpenStar v).isOpen.preimage T.homeomorph.symm.continuous

/-- The common vertex star of a finite collection of vertices. -/
def openStarIntersection (s : Finset (Fin T.vertices)) : Opens X where
  carrier := T.homeomorph.symm ⁻¹'
    (T.complex.openStarIntersection s : Set T.complex.FiniteRealization)
  is_open' := (T.complex.openStarIntersection s).isOpen.preimage T.homeomorph.symm.continuous

/-- The vertex stars form an open cover of the space. -/
theorem iUnion_vertexOpenStar : (⋃ v, (T.vertexOpenStar v : Set X)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : T.homeomorph.symm x ∈
      ⋃ v, (T.complex.vertexOpenStar v : Set T.complex.FiniteRealization) := by
    rw [T.complex.iUnion_vertexOpenStar]
    exact Set.mem_univ _
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨v, hv⟩

@[simp] theorem mem_openStarIntersection (s : Finset (Fin T.vertices)) (x : X) :
    x ∈ T.openStarIntersection s ↔ ∀ v ∈ s, x ∈ T.vertexOpenStar v := Iff.rfl

/-- The common-star intersection in the triangulation is homeomorphic to its model
in barycentric coordinates. -/
def openStarIntersectionHomeomorph (s : Finset (Fin T.vertices)) :
    T.openStarIntersection s ≃ₜ T.complex.openStarIntersection s := by
  let S : Set T.complex.FiniteRealization := T.complex.openStarIntersection s
  change (T.homeomorph.symm ⁻¹' S) ≃ₜ S
  exact T.homeomorph.symm.isEmbedding.homeomorphOfSubsetRange (fun x _ => T.homeomorph.symm.surjective x)

/-- Every inhabited intersection of a nonempty collection of vertex stars is contractible. -/
theorem contractibleSpace_openStarIntersection {s : Finset (Fin T.vertices)} (hs : s.Nonempty)
    (h : Nonempty (T.openStarIntersection s)) : ContractibleSpace (T.openStarIntersection s) := by
  let e := T.openStarIntersectionHomeomorph s
  let : ContractibleSpace (T.complex.openStarIntersection s) :=
    T.complex.contractibleSpace_openStarIntersection hs (h.map e)
  exact e.contractibleSpace

end FiniteTriangulation

/-- The compact real algebraic case of the finite semialgebraic triangulation theorem. -/
def CompactRealAlgebraicTriangulationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (I : Ideal (MvPolynomial ι ℝ)), IsCompact (MvPolynomial.zeroLocus ℝ I) →
    Nonempty (FiniteTriangulation (MvPolynomial.zeroLocus ℝ I))

end Langlands.Topology
