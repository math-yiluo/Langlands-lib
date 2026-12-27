# Multiplicativity of outside double coset sums

This is an elementary step in relating the outside classes in Arthur,
*A stable trace formula I. General expansions*, §3, pp. 42–43, to the
joint spherical character of an adelic representation. It uses the
transversal convention of `HasSphericalCharacter` in
`Langlands.TraceFormula.TwistedDiscrete.Selection`.

For transversals $s$ of $KgK/K$ and $t$ of $KyK/K$, `Separated` requires
that every $gky$ with $k\in K$ belong to $KgyK$ and that the coset $abK$
determine $aK$ when $a\in s$ and $b\in t$. `Separated.transversal`
proves that the products $ab$ give a transversal of $KgyK/K$. Indeed,
the first hypothesis puts them in the double coset. To cover $ugyvK$
with $u,v\in K$, first choose $a$ in $ugK$, then $b$ in
$a^{-1}ugyvK$. Uniqueness follows from the second hypothesis and
uniqueness in each transversal. This argument also proves injectivity of
the multiplication map on the Cartesian product. `Separated.eigenvalue`
therefore rewrites the sum of translates on a nonzero fixed vector as an
iterated sum and applies the two spherical eigenvalue equations.

`separated_place` proves separation when the first set consists of
one-place insertions at a place outside the excluded set and the second
is an outside transversal for an element trivial at that place. Split
an intervening level element into its chosen coordinate and the other
coordinates. The two pieces commute past the opposite factors. Projecting
a product coset to the chosen coordinate recovers the first coset because
the second representative projects into the level there.
