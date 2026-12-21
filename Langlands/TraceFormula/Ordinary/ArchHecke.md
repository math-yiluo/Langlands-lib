# Compact types and the archimedean Hecke inclusion

For a real reductive realization `R` of $G$ write $K$ for its distinguished
maximal compact subgroup. Arthur, *On elliptic tempered characters*, §1,
p. 82, singles out the left and right $K$-finite part of $C_c^\infty(G)$.
Here the same condition is applied to smooth functions satisfying Arthur's
inverse central character law and compact support modulo $Z$ as in
`Ordinary.Archimedean` and *A stable trace formula I*, §1, pp. 13–14 of the
retained PDF. The identifications and the density reduction below are derived
from these definitions.

## Two equivalent descriptions of the compact condition

`archTypes_iff` and `mem_archHecke_iff` show that the compact variable
condition in `archHecke` is equivalent to the existence of a finite-dimensional
subspace of functions on $G$ containing all

$$x\longmapsto f(k x l),\qquad k,l\in K.$$

Indeed, suppose $F(x,\cdot)$ belongs to a fixed finite-dimensional space $E$
for every $x$. The image of the dual of $E$ under
$\lambda\mapsto (x\mapsto \lambda(F(x,\cdot)))$ contains every function
$F(\cdot,y)$, by taking evaluation at $y$. `Arch.finiteRows` proves this
observation for arbitrary sets. Applying it in both directions to
$F(x,(k,l))=f(kxl)$ gives the equivalence. In particular the use of a
finite-dimensional space of compact slices in the inductive limit does not
require a bound on the multiplicity of a type in all tests.

## Trivial central subgroup

For $Z=1$, the map $G/Z\to G$ inverse to the quotient projection is
continuous by the quotient topology. A projected compact bound therefore
bounds the support in $G$ by a compact set, which is closed by Hausdorffness.
Conversely the image of a compact support gives such a bound. As the central
law is then automatic, `archCompact_bot` identifies the compact carrier with
`R.smoothTestFunctions`. `archHecke_bot` identifies the Hecke carrier with
`R.biKFiniteTestFunctions` by the compact variable equivalence.

`archManifoldEquiv` and `archBiKFiniteEquiv` give the resulting complex
linear equivalences to `Langlands.Analysis.ManifoldTestFunction` in the
exponential charts and to the bi-finite subspace, respectively. They preserve
all point values. These comparisons are algebraic. The topologies on the
ordinary tests are those of `Ordinary.Archimedean`.

## Approximation

`archHeckeInclusion` is the continuous linear inclusion in `archCompact`.
Each piece with fixed support and compact types maps to the compact piece
with the same support. Both piece topologies are induced by the same family
of derivative maps. Factoring through the latter piece proves continuity by
the locally convex limit property. Injectivity follows by evaluation.

`ArchHeckeDensityStatement` asserts density of this inclusion for a closed
central subgroup and a continuous unitary character. This is a separate
approximation assertion suggested by the two compact actions, with the
compact test topology as target. `archHecke_dense_of` proves that this
assertion together with `ArchCompactDensityStatement` gives the continuous
dense inclusion of the Hecke space in the Schwartz space. Indeed $Z$ is
closed as the kernel of the given continuous projection onto a Hausdorff
group. The composition of the two inclusions has dense range by continuity
of the second map, and still acts by the identity on functions.
