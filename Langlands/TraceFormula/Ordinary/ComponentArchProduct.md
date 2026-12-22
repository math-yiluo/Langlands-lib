# Archimedean tests on pairs of rational components

Arthur's two-copy construction in *A stable trace formula III*, §6,
p. 74 of the retained PDF, uses the character $\zeta\times\zeta^{-1}$.
We apply the local conventions of *A stable trace formula I*, §1,
pp. 13–14 of the retained PDF, separately to every pair of rational
components. This includes pairs of distinct components of a reductive
$K$-group.

For a family of spaces $X_i$ and models $D_{ij}$ on $X_i\times X_j$,
`TestModel.pairs` consists of functions on two copies of the disjoint
union whose restriction to each pair belongs to $D_{ij}$.
`pairsEquiv` gives the linear homeomorphism to the product of the test
spaces. The inverse evaluates a family of tests at the two given tags
and the two underlying points. The induced topology is already locally
convex. `pairs_dense` assembles continuous injective inclusions with
dense range by conjugating the coordinatewise maps by these equivalences
and using density in the product topology.

Given real reductive structures on the component groups,
`RationalTest.heckeArchPair` uses `archHeckeProduct` on each pair,
with joint smoothness, compact types and compact support modulo the
product of the two central images. Given also real reductive structures
on the quotients, `schwartzArchPair` uses the full `archSchwartzProduct`
on each pair with the same quotient maps and choices of Iwasawa
coordinates as `schwartzArch`. For either space, writing $z_i$ and
$w_j$ for the images of two elements of the common central torus, the
character law is

$$
 F((i,z_i x),(j,w_j y))
 =(\zeta(z)\zeta(w)^{-1})^{-1}F((i,x),(j,y)).
$$

`heckeArchTensorConj` and `schwartzArchTensorConj` restrict the first
input to component $i$ and conjugate the second on component $j$.
The product tensor formulas give the value $f(i,x)\overline{g(j,y)}$.
In the Schwartz case the tensor is jointly continuous by continuity of
the component projections, conjugation and the two-factor tensor,
followed by `pairsEquiv` in reverse.

For a Hausdorff base field and a continuous common character,
`heckeArchPair_dense_of` deduces continuous dense inclusion from
`ArchProductDensityStatement`. The two quotient homomorphisms are
continuous open surjections with the required kernels, and both component
characters are continuous by transport from the common torus.
