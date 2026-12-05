import Langlands.Topology.SemialgebraicTriangulation.Reduction
import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyProof
import Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionProof
import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShearProof
import Langlands.Topology.SemialgebraicTriangulation.SectionLiftProof

/-! # Finite triangulation of compact real algebraic sets

`compactRealAlgebraicTriangulation` proves `CompactRealAlgebraicTriangulationStatement`: the
zero locus of an ideal of `MvPolynomial ι ℝ`, for a finite type `ι`, has a finite
triangulation in barycentric coordinates whenever it is compact. It applies the implication
`compactRealAlgebraicTriangulationReduction` to the proofs of its four premises. -/

set_option autoImplicit false

namespace Langlands.Topology

open SemialgebraicTriangulation

/-- Every compact real algebraic set in finitely many variables has a finite triangulation
in barycentric coordinates. -/
theorem compactRealAlgebraicTriangulation : CompactRealAlgebraicTriangulationStatement :=
  compactRealAlgebraicTriangulationReduction cylindricalAdjacency barycentricSubdivision
    quasiMonicShear sectionLiftTriangulation

end Langlands.Topology
