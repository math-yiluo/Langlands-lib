# The archimedean points of the units of a split algebra and `GL_n(E_∞)`

Let `E` be a number field, `A` a finite-dimensional `E`-algebra, `G' = Aˣ` its unit group
scheme (`FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`) and
`E_∞ = InfiniteAdeleRing E = E ⊗ ℝ` the archimedean adele ring of `E`. Suppose given a matrix
chart, an isomorphism of `E_∞`-algebras

`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)`.

## `divisionInfiniteChart`

`divisionInfiniteChart E A n sInf` is an isomorphism of topological groups

`G'(E_∞) = InfiniteAdelicGroupPoints E G'  ≃ₜ*  InfiniteAdelicGL E n = GL_n(E_∞)`.

It is the composite of two isomorphisms of topological groups.

1. `FiniteAlgebraUnits.affinePointsContinuousEquiv` identifies the points `G'(E_∞)`, with the
   topology of evaluation of global functions (the topology that `InfiniteAdelicGroupPoints`
   carries), with the unit group `(E_∞ ⊗[E] A)ˣ`, where `E_∞ ⊗[E] A` carries its topology as a
   finite free module over the topological ring `E_∞` and the unit group the induced topology
   of pairs `(x, x⁻¹)`.
2. The chart `sInf` and its inverse are `E_∞`-linear maps between modules with the module
   topology (on `M_n(E_∞)` the product topology is the module topology), so they are
   continuous, and `Units.mapEquiv sInf` is an isomorphism of topological groups
   `(E_∞ ⊗[E] A)ˣ ≃ (M_n(E_∞))ˣ = GL_n(E_∞)`.

## `divisionInfiniteChart_apply`

By construction, for `x ∈ G'(E_∞)`,

`divisionInfiniteChart E A n sInf x = Units.mapEquiv sInf (finiteAlgebraInfiniteUnitEquiv E A x)`,

where `finiteAlgebraInfiniteUnitEquiv` is the identification of `G'(E_∞)` with
`(E_∞ ⊗[E] A)ˣ` as abstract groups. This is the formula by which
`DivisionAlgebraCuspidalProductTraceComparisonStatement` transports an archimedean test
function on `GL_n(E_∞)` to `G'(E_∞)`; the chart shows that this transport is along an
isomorphism of topological groups, so Haar measures, unitary representations and their
integrated operators can be carried from `G'(E_∞)` to `GL_n(E_∞)`
(`Langlands.TraceFormula.ArchimedeanUnitary.transport`).
