# The unitary obstruction and the pair expansion

`pairExpansionUnitary` proves `PairExpansionUnitaryStatement`. The argument
is conditional throughout. It starts with the stated data on geometric
points over the algebraic closure $k$ of a number field $F$. It constructs
neither a number-field realization nor a counterexample to the unconditional
expansion.

## From a commutant bound to ellipticity

Write $S$ for the image of the stable subgroup on geometric points. By
`SpecialPrenormObstruction.unitary_commutant`, every $z\in G(k)$ commuting
with $S$ satisfies $z^4=1$. In particular this holds on the geometric centre
of $G$. It holds also on the geometric centre of the stable subgroup, since
the inclusion into $G$ is injective on geometric points and has image $S$.

For either group $H$, let $\nu:\mathbb G_m\to H$ be a central cocharacter.
Every $x\in k^\times$ is $y^4$ for some $y\in k^\times$, so
$\nu(x)=\nu(y)^4=1$. The multiplicative group is reduced and locally of
finite type over $F$, and $H$ is separated. Consequently equality on
$k$-points gives equality of morphisms by `SplitExistence.ext_of_extPoints`.
This proves `HasTrivialSplitCenter` for both groups.

To see that the trivial torus is a split component, take any central split
subtorus $i:A\to H$. Every cocharacter of $A$ is killed by $i$, hence
is zero by monicity. The identity of $A$ is therefore the zero morphism by
extensionality on cocharacters, so the factorization map from the trivial
torus to $A$ is an isomorphism. This reasoning works without connectedness
of $H$. In `elliptic_of_commutant` the trivial torus of the stable subgroup
maps to the trivial torus of $G$. Its range is contained in the twisted
centre. Every split subtorus of that centre is central in $G$ and therefore
factors through this trivial torus by `IsSplitComponent.exists_factor`.
This gives the required maximality. Together with quasi-semisimplicity
it proves ellipticity.

For $G$, which is connected reductive, `HasTrivialSplitCenter.characters`
gives triviality of its rational character group. The real dual and its
quotient by the fixed subspace are then trivial. The quotient difference
equals the identity endomorphism and is a unit, giving `SplitRegular`.

## Summability in the necessary direction

`PairExpansion.ellipticPrenorms_of_pairExpansion` first assumes all the
global comparison inputs listed in `PairExpansionUnitaryStatement` and
also `PairExpansionStatement`. Fix measures, a character, a test function
and a system of stable rational elliptic representatives $S_0$. Choose a
system of rational representatives by `ellipticClasses` and a pair system
by the pair expansion. Prestabilization from rational summability and
Poisson summation gives a summable series of character blocks indexed by
$S_0$. The pair expansion gives a summable series of individual pair terms.
Both sums give the same trace after multiplication by the same positive
factor, so they agree.

Let $T\subset S_0$ consist of the representatives admitting a special
prenorm. Regroup the individual terms by stable special class using
`HasSum.tsum_fiberwise`. By `sum_realized_blocks` and special comparison,
the regrouped series sums to the character blocks on $T$. Uniqueness of
the sum gives equality with the sum over $S_0$, so the complementary
series has sum zero. This is `OmittedBlocksVanish`. The detection theorem
`ellipticPrenorms_of_vanishing` now gives a special prenorm at every rational
elliptic point. In this direction no finiteness input is needed to justify
regrouping, since the pair expansion supplies the required summability.

Finally `unitary_obstruction` excludes every special prenorm at $1$ for the
given twisted inner form. Since $1$ is elliptic and the twist satisfies
`SplitRegular`, this contradicts `EllipticPrenorms` directly and, under
the indicated global comparison hypotheses, the pair expansion as well.
