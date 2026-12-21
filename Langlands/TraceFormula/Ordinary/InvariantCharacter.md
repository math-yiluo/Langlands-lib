# Local invariantization on the unitary dual

The formulas are from Arthur, *A stable trace formula I. General expansions*,
§2, pp. 26–27, and §3, pp. 38–39. We work at a level for the represented
semistandard Levis of one group, with a common central character. For the
inducing Levi $M$, `Rep M` consists of the unitary classes on $M_V^Z$ with
the specified central character. The formula applies even when the class
is outside the tempered dual.

## The regular integral

`Twists M` is the Pontryagin dual of the actual height image of $M_V$
modulo the heights of $M_V^Z$. A character of this quotient gives `twist`
by composition with height and the quotient map. `twist_trivial` proves it
is trivial on the group on which the class is given. This choice uses the
whole height domain, so twists preserve the restriction without a separate
surjectivity assumption on local central heights.

`SpectralOperators` supplies the local measures and traceability on the
level spaces. Its field `op` supplies the weighted operators along a regular
axis for each proper pair $M<N$ and class $\pi$. In Arthur's application the
action is that of an extended test in the induced representation at a twist
of an extension of $\pi$, and the weight comes from the normalized
intertwining operators. `proper_apply` gives the resulting formula

$$
J_M^N(\pi,f)=\int \operatorname{tr}(W_\xi A_\xi(f))\,d\xi.
$$

It uses `WeightedOperators.regular` at additive height zero with the supplied
Haar measure. The input includes integrability for every test. The diagonal
uses `CentralDatum.Level.ordinaryTrace` directly on $M_V^Z$.

## Proper Levi subtraction

`coordinatesMap` evaluates the ordinary trace on a selected subset of the
unitary dual. `properMap` evaluates the integral on the same subset. In
(2.3) the intended subset is the tempered dual. `CharacterData.image` is
the assertion that each such weighted image has a Hecke representative.
`transforms` restricts the codomain to this range, so the same maps can be
used in `invariant` and `invariantAt`. `match_phi` uses the right inverse of
the ordinary trace map to compute every selected coordinate of the lift.

`invariantCharacterOn` applies `LeviSystem.localTerm` to these operators
and lifts. It subtracts the terms for strict subgroups of $N$ with **no**
Weyl ratios. Terms for groups which do not contain $M$ vanish. The value on
$M$ is its ordinary trace. On a selected class and for $M<N$, the term for
$M$ cancels the weighted trace by `match_phi`, and all other terms vanish
by induction. `invariantCharacter` specializes to the ambient group.

These results are conditional on the supplied operators, analytic conditions,
choice of coordinates and image property. They do not construct normalized
intertwiners, identify the tempered set, prove independence of extensions,
or prove factorization through the invariant test image. The nonunitary
chamber prescription of `WeightedFourier` is separate from this unitary
application.
