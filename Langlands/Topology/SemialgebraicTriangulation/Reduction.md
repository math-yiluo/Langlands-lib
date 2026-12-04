# Finite triangulation of compact real algebraic sets from four statements

Lean module: `Langlands.Topology.SemialgebraicTriangulation.Reduction`.

## Statement

The module states and proves the implication

```
CylindricalAdjacencyStatement → BarycentricSubdivisionStatement →
  QuasiMonicShearStatement → SectionLiftTriangulationStatement →
  CompactRealAlgebraicTriangulationStatement
```

The proposition is `CompactRealAlgebraicTriangulationReductionStatement` and its proof
is the theorem `compactRealAlgebraicTriangulationReduction`, both in the namespace
`Langlands.Topology.SemialgebraicTriangulation`. The conclusion is
`Langlands.Topology.CompactRealAlgebraicTriangulationStatement` of
`Langlands.Topology.CompactRealAlgebraicTriangulation`: for a finite type `ι` and an
ideal `I` of `MvPolynomial ι ℝ` with compact real zero locus, the zero locus has a finite
triangulation in barycentric coordinates. The four premises are the propositions of the
modules `CylindricalAdjacency`, `BarycentricSubdivision`, `QuasiMonicShear` and
`SectionLift` in the same directory. The premises stay explicit hypotheses: this module
proves none of them, so it gives no unconditional proof of the triangulation statement.

## Proof

The proof follows Coste's proof of the triangulation theorem, by induction on the
dimension. Points of `ℝ^(n+1)` are written `Fin.cons t x`, with fibre coordinate `t`
(the variable `X 0`) and base point `x : Fin n → ℝ`, as in `CylindricalAdjacency`.

### The induction statement

- `SignSaturated P S`: every preconnected set `Z ⊆ ℝ^n` on which each member of the
  finite family `P` has constant sign and which meets `S` lies in `S`.
- `SignTriangulable P S`: there are a finite abstract simplicial complex `K` on some
  `Fin N` and a homeomorphism `h : K.FiniteRealization ≃ₜ S` such that each member of
  `P` has constant sign on the image of every open simplex. Two points of
  `K.FiniteRealization` lie in the same open simplex when they have the same
  `positiveCoordinates`.
- `signTriangulable`: under the four premises, every compact `P`-saturated set
  `S ⊆ ℝ^n` is `P`-triangulable. The proof is by induction on `n`.

### Base case

`signTriangulable_zero`: `ℝ^0` is a point. An empty `S` is the realization of the
complex `⊤` on `Fin 0`, which is empty because its coordinates would sum to `0`. A
nonempty `S` is the realization of `⊤` on `Fin 1`, the single point with coordinate `1`.
The sign condition holds because `S` has at most one point.

### Shear to the quasi-monic case

`signTriangulable_succ` applies `QuasiMonicShearStatement` to the nonzero members of `P`
and obtains a parameter `a`. `shearPoint a x` is the point with first coordinate `x 0`
and coordinates `x (j + 1) + a j * x 0`. Then `eval_shear` gives
`eval x (shear a p) = eval (shearPoint a x) p`, and `shearHomeomorph a` is a
homeomorphism of `ℝ^(n+1)` with inverse `shearPoint (-a)`. Let `P₁` be the image of the
nonzero members of `P` under `shear a`, which are quasi-monic in `X 0`. The preimage of
`S` under the shear is compact and `P₁`-saturated. Composing its `P₁`-adapted
triangulation with the shear gives a `P`-adapted triangulation of `S`; the zero
polynomial has constant sign everywhere.

### The quasi-monic step

`signTriangulable_succ_of_isQuasiMonic` treats a family `P` whose members are
quasi-monic in `X 0` (`IsQuasiMonic`, the hypothesis of `CylindricalAdjacencyStatement`).

1. *Closing under fibre derivatives.* `finSuccEquiv_pderiv_zero` identifies `∂/∂X 0`
   with the derivative of polynomials in `X 0`. A nonzero derivative of a quasi-monic
   polynomial of degree `d` with leading coefficient `c` is quasi-monic with leading
   coefficient `c * d` (`IsQuasiMonic.pderiv_zero`). Let `D` be the largest degree in
   `X 0` of a member of `P`. `exists_pderiv_closed` takes `Q` to be the nonzero iterated
   derivatives of order at most `D` of the members of `P`. Then `Q` contains `P`, consists
   of quasi-monic polynomials and is closed under `∂/∂X 0`. `CylindricalAdjacencyStatement`
   applied to `Q` gives a finite family `P'` in the base variables.
2. *Cells.* Let `Z` be preconnected, and let the functions `ξ j` be continuous and
   strictly ordered on `Z`. `cellOver Z ξ x₀ t₀` is the set of points `Fin.cons t x`
   with `x ∈ Z` such that `t` has the same signs relative to the `ξ j x` as `t₀` has
   relative to the `ξ j x₀`. `exists_continuousOn_section` gives a continuous section
   inside such a cell. It uses `ξ i` itself when `t₀ = ξ i x₀`, and the mean of the two
   neighbouring functions for a bounded band. For the top band it uses `ξ` of the last
   index plus `1`, and for the bottom band `ξ` of the first index minus `1`; with no
   functions it uses `0`. `isPreconnected_cellOver` shows the cell is preconnected: it is
   the union of the graph of the section and of vertical segments joining each point of
   the cell to that graph. `exists_mem_cellOver` shows the cell lies over all of `Z`.
   Let `S` be `P`-saturated and contain `Fin.cons t₀ x₀`. Suppose `P ⊆ Q` and the members
   of `Q` have constant sign on cells, as in the last clause of
   `CylindricalAdjacencyStatement`. Then `cellOver_subset_of_signSaturated` shows the
   whole cell lies in `S`.
3. *The base.* `baseProj S` is the image of `S` under `Fin.tail`. It is compact
   (`isCompact_baseProj`) and `P'`-saturated: a cell through a point of `S` over a
   preconnected `P'`-sign-invariant set `Z` lies in `S` and over all of `Z`. The
   induction hypothesis gives a finite complex `L₀` and `g₀ : |L₀| ≃ₜ baseProj S`. Each
   member of `P'` has constant sign on every image `C₀ τ₀` of an open simplex of `L₀`.
   These images are preconnected (`isPreconnected_openSimplex`: open simplices are
   convex). So `CylindricalAdjacencyStatement` gives, for every `τ₀`, strictly ordered
   functions `ξ₀ τ₀ j` over `C₀ τ₀`, continuous on its closure.
4. *Subdivision.* `BarycentricSubdivisionStatement` applied to `L₀` gives a complex `L`
   and `φ : |L| ≃ₜ |L₀|`. For every face `τ` of `L` it gives a set `τf τ` of vertices of
   `L₀` such that `φ` maps the open simplex of `τ` and the vertex point of some vertex
   `v ∈ τ` into the open simplex of `τf τ`. Put `g = g₀ ∘ φ`.
5. *Lifting.* `SectionLiftTriangulationStatement` is applied to `L` with
   `l τ = l₀ (τf τ)` and `ζ τ j = ξ₀ (τf τ) j ∘ g`, and to
   `St = {(x, t) | Fin.cons t (g x) ∈ S}`. Its hypotheses hold as follows:
   - continuity: `g` maps the closure of the open simplex of `τ` into the closure of
     `C₀ (τf τ)`;
   - strict order: `g` maps the open simplex of `τ` into `C₀ (τf τ)`;
   - restriction to faces: for `ρ ⊆ τ` and `x` in the open simplex of `ρ`, the point
     `x` lies in the closure of the open simplex of `τ` (`mem_closure_openSimplex`). So
     `g x` lies in the closure of `C₀ (τf τ)` and in `C₀ (τf ρ)`. By the third clause
     of `CylindricalAdjacencyStatement`, both sets of values are the set of `t` at which
     some member of `Q` vanishes at `Fin.cons t (g x)`;
   - vertices: two distinct functions over `τ` differ at the vertex point of `v`,
     because `g` sends that point into `C₀ (τf τ)`, where the functions are strictly
     ordered;
   - compactness: `St` is homeomorphic to `S` through `liftHomeomorph g`, which sends
     `(x, t)` to `Fin.cons t (g x)`;
   - cells: `cellOver_subset_of_signSaturated` over `C₀ (τf τ)`.

   The result is a complex `K` and `h : |K| ≃ₜ St`. The composite of `h` and
   `liftHomeomorph g` is a homeomorphism `|K| ≃ₜ S`. Points of one open simplex of `K`
   are sent to points `Fin.cons t x` and `Fin.cons t' x'`. Here `x` and `x'` are images
   under `g` of points of one open simplex `τ` of `L`, and `t`, `t'` have the same signs
   relative to the functions `ξ₀ (τf τ) j` at `x` and `x'`. The last clause of
   `CylindricalAdjacencyStatement` then gives equal signs for the members of
   `P ⊆ Q`.

The subdivision serves the vertex hypothesis of `SectionLiftTriangulationStatement`
(property † in Coste's proof). The functions are taken over the images of the open
simplices of `L₀` before subdivision, so two distinct functions over a face `τ` of `L`
already differ at the vertex of `τ` sent into the open simplex of `τf τ`.

### The real algebraic set

`compactRealAlgebraicTriangulationReduction`: by the Hilbert basis theorem the ideal `I`
is generated by a finite set `s`. The zero locus of `I` is then the set of common zeros
of `s`. Through `Fintype.equivFin ι`, `ℝ^ι` is homeomorphic to `ℝ^n`, where `n` is the
cardinality of `ι`. The zero locus corresponds to a compact set `S ⊆ ℝ^n` cut out by the
renamed generators. `S` is saturated for these polynomials: a set on which they have
constant sign and which meets `S` has all of them vanishing everywhere. Composing the
triangulation from `signTriangulable` with the homeomorphism gives the finite
triangulation of the zero locus.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`):

- Theorem 3.12 and its proof, printed pp. 51–54 (PDF pp. 52–55);
- the linear change of coordinates making polynomials quasi-monic, proof of
  Proposition 3.7, printed p. 47 (PDF p. 48);
- Lemma 3.5, printed pp. 44–46 (PDF pp. 45–47);
- barycentric subdivision, section 3.2.1, printed p. 51 (PDF p. 52).

Coste triangulates a compact semialgebraic set compatibly with finitely many
semialgebraic subsets, and the base of his induction step comes from a cylindrical
algebraic decomposition. Here the sets are saturated for a family of polynomials. The
induction hypothesis, applied to the projection with the family `P'`, already gives
open simplices on which the members of `P'` have constant sign, so no decomposition of
the base is needed. The construction of the lifted complex in Coste's proof is the
content of `SectionLiftTriangulationStatement`.
