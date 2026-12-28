# Ellipticity and finite central quotients

`EllipticLift.geometry` supplies the image and ellipticity assertions
in `CentralQuotientReduction.Geometry` for the reduction of Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8,
Lemma 8.2, pp. 56–57. It still takes the Weyl weight comparison and
reductivity of proper elliptic connected centralizers as hypotheses.

The argument for `finite_order_of_weyl` and `elliptic_iff` uses only
the `FullWeyl` part of `EnumerationInput`. An algebraic matrix group with finite identity
component has trivial identity component by idempotence and discreteness.
It is therefore reductive under the given definition. Its based torus
is trivial, so its full Weyl enumeration surjects onto the group. This
proves finiteness in `finite_of_neutral`.

For $s$ in a connected algebraic group let $C$ be its centralizer.
Both $C$ and its centre $Z$ are algebraic since commuting with a given
matrix is a polynomial condition. Suppose $Z(C^\circ)$ is finite.
The inclusion $Z^\circ\le C^\circ$ takes values in $Z(C^\circ)$,
so `finite_of_neutral` makes $Z$ finite. In particular $s\in Z$ is
annihilated by $X^{|Z|}-1$. This polynomial is squarefree over
$\mathbb C$, hence $s$ is semisimple. This gives the converse to the
finite-centre clause of ellipticity without a reductivity assumption
on $C$.

For eligible groups, `FiniteComponentLift.image` makes the restriction
to the connected centralizers surjective. Its central kernel has the
order of a subgroup of the original finite kernel. The centre order
formula of `SigmaReductions.center_order` now gives equivalent
finiteness on the two sides, since `Nat.card` vanishes for infinite
groups and the kernel has positive order. Applying `elliptic_iff` on
both sides proves `elliptic`.
