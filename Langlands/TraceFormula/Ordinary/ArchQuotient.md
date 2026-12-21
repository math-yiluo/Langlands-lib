# A Schwartz model independent of Iwasawa coordinates

Fix the real reductive structures $R$ on $G$ and $S$ on $Q$. For the
central quotient interpretation, take $\pi:G\to Q$ continuous, open and
surjective with central kernel $Z$, and $\zeta$ a continuous circle
character of $Z$. The construction `archSchwartzOf R Z ζ π S` gives the
space of $\zeta^{-1}$-equivariant Schwartz tests with weights pulled back
from $Q$. This specializes `Ordinary.Archimedean`, following Arthur,
*A stable trace formula I*, §1, pp. 13–14 of the retained PDF, and the
mixed derivative convention of Knapp, *Representation Theory of Semisimple
Groups* (1986), p. 450, before Proposition 12.16.

The definition uses `nonempty_iwasawaCoordinates` on $S$ to choose a
system of coordinates. The theorem `archSchwartzOf_eq` identifies the
whole `TestModel` with `archSchwartz` for **every** such system. Indeed,
`sphericalXi_eq_of_iwasawaCoordinates` gives equality of the spherical
functions. Substitution leaves both the carrier and the topology unchanged.
The real reductive structure and the quotient map stay fixed throughout.

For a pair $p$ of invariant derivative words and a point $g$, the linear
functional `archDerivativeAt` is continuous. Apply the defining supremum
bound at exponent zero to get

$$
 |D_p f(g)|\le \Xi_S(\pi(g))\,\nu_{p,0}(f).
$$

The right side is a continuous seminorm by `archSchwartz_withSeminorms`
and positivity of the spherical function. Taking both words empty gives
continuous point evaluations. The injective continuous map to all
functions with the pointwise topology proves the Hausdorff property.
This argument works even for the formal pullback by any homomorphism.

There are three specializations.

* `archQuotientSchwartz` uses the topological quotient $G/Z$, given
  a real reductive structure on that group.
* `archOrdinarySchwartz` uses the trivial central subgroup and the
  identity, with $S=R$.
* `archSplitSchwartz` uses the norm-one projection of `ArchNormOne` for
  a group of inner type.

For each, the corresponding `dense_of` lemma applies compact approximation
and compact-type approximation as hypotheses. The quotient map, identity
and norm-one projection respectively supply the open surjection and the
kernel calculation required by that argument.
