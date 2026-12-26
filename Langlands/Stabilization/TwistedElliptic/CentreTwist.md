# The twist on the dual centre and split lattice

Let $T$ be an `EndoscopicTorus` in a quasi-split chart with automorphism
$\theta^*$. The torus comes with the restriction $t$ of $\theta^*$ and a
simply connected derived cover. Use `T.choice` for the resulting presentation
of the algebraic fundamental group $M$. The convention on cocharacters is
$\nu\mapsto t\circ\nu$, as required for adjointness with pullback of characters.

`twistX_corootImage` identifies the image of the simply connected cocharacters
with the absolute coroot span. A geometric root datum for the marked torus
provides a permutation which carries each coroot to its image under $t$.
The span is therefore preserved in both directions. `centrePull` descends this
automorphism to $M$. It commutes with Galois by naturality of the action on
cocharacters since $t$ is defined over the ground field.

`splitPull` descends once more to $M_\Gamma/(M_\Gamma)_{\rm tors}$ by transport
of coinvariants and preservation of torsion. `splitPull_apply` and
`centrePull_projection` describe both maps on the canonical generators.

For a twisted inner form $G$, `innerPair` first transports a rational
character of $G$ to the quasi-split group with `MarkedCharacters.innerEquiv`,
then uses `FundamentalPairing.pair`. Injectivity follows from these two maps.
`innerPair_range` uses the extension property `MarkedCharacters.Extends` for
the marked torus to get exactly the Galois invariant functionals on $M$.
`innerPair_adjoint` needs no extension hypothesis. It follows on generators
from compatibility of inner descent with the twist and adjointness on the
quasi-split torus.

This construction gives the actions and the pairing used to compare the
split spaces in Labesse (2004), V.1, p. 521, and Mœglin–Waldspurger, vol. 2,
VI.6.2, p. 706. The integral comparison is derived here using the quotient
presentation and the marked torus.
