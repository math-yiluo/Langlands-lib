# Proof of finite triangulation of compact real algebraic sets

Lean module: `Langlands.Topology.CompactRealAlgebraicTriangulationProof`.

The theorem `Langlands.Topology.compactRealAlgebraicTriangulation` proves exactly the
proposition `Langlands.Topology.CompactRealAlgebraicTriangulationStatement` of the module
`Langlands.Topology.CompactRealAlgebraicTriangulation`: for a finite type `ι` and an ideal `I`
of `MvPolynomial ι ℝ` whose real zero locus is compact, that zero locus has a finite
triangulation, that is, an abstract simplicial complex on some `Fin N` and a homeomorphism of
its barycentric realization with the zero locus.

## Proof

The proof is a single application of the implication
`Langlands.Topology.SemialgebraicTriangulation.compactRealAlgebraicTriangulationReduction`
(module `Langlands.Topology.SemialgebraicTriangulation.Reduction`), which proves

```
CylindricalAdjacencyStatement → BarycentricSubdivisionStatement →
  QuasiMonicShearStatement → SectionLiftTriangulationStatement →
  CompactRealAlgebraicTriangulationStatement
```

to the theorems proving its four premises, all in the namespace
`Langlands.Topology.SemialgebraicTriangulation`:

| Premise | Theorem | Module |
| --- | --- | --- |
| `CylindricalAdjacencyStatement` | `cylindricalAdjacency` | `SemialgebraicTriangulation.CylindricalAdjacencyProof` |
| `BarycentricSubdivisionStatement` | `barycentricSubdivision` | `SemialgebraicTriangulation.BarycentricSubdivisionProof` |
| `QuasiMonicShearStatement` | `quasiMonicShear` | `SemialgebraicTriangulation.QuasiMonicShearProof` |
| `SectionLiftTriangulationStatement` | `sectionLiftTriangulation` | `SemialgebraicTriangulation.SectionLiftProof` |

The four premises say, in turn:

- `CylindricalAdjacencyStatement`: for a finite family `Q` of real polynomials in
  `X 0, …, X n` that is quasi-monic in `X 0` and closed under `∂/∂X 0`, there is a finite
  family `P'` of polynomials in the base variables such that over every preconnected set `C`
  on which each member of `P'` has constant sign, the roots in `X 0` of the members of `Q`
  are the values of finitely many strictly ordered functions, continuous on the closure of
  `C` and still giving exactly the roots there, and each member of `Q` has constant sign on
  every graph and band they cut out over `C`;
- `BarycentricSubdivisionStatement`: every finite abstract simplicial complex has a
  subdivision with a homeomorphism of barycentric realizations that sends each open simplex
  into one open simplex of the original complex and has, for each of its simplices, a vertex
  sent into that same open simplex;
- `QuasiMonicShearStatement`: for every finite family of nonzero real polynomials in
  `n + 1` variables there are real numbers `a j` such that after the substitution
  `X (j + 1) ↦ X (j + 1) + a j · X 0` every member is quasi-monic in `X 0`;
- `SectionLiftTriangulationStatement`: given strictly ordered real functions over each open
  simplex of a finite complex, continuous on the closed simplex, compatible along faces and
  separated at vertices, a compact subset of the product of the realization with `ℝ` that is
  a union of the graphs and bands they define is homeomorphic to the realization of a finite
  complex whose open simplices are sent into single graphs or bands over single open
  simplices.

Each statement's Markdown page explains it and cites its source. The reduction module's
Markdown page describes the induction on the number of variables that combines them.

## Source

The route is the proof of the triangulation theorem in M. Coste, *An introduction to
semialgebraic geometry* (2002), Theorem 3.12 (printed pp. 51–54, PDF pp. 52–55), applied to
the compact zero locus of a finite generating set of the ideal (Hilbert's basis theorem,
`IsNoetherian.noetherian` in the reduction): the induction on dimension, the shear to
the quasi-monic case (proof of Proposition 3.7, printed p. 47), the cylindrical decomposition
with continuously extending sections (Theorem 2.19, Thom's lemma Proposition 3.2 and
Lemma 3.5), the barycentric subdivision of the base triangulation (§3.2.1, printed p. 51) and
the lifting of the triangulation through the graphs and bands (printed pp. 52–54). The
statement itself is the compact algebraic case of S. Łojasiewicz, *Triangulation of
semi-analytic sets* (1964), Theorem 3, as explained on the statement's Markdown page.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
