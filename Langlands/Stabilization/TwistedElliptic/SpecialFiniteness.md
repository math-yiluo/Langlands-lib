# Finiteness of the special classes meeting a compact set

## The statement

`SpecialFinitenessStatement` is the finiteness input for the sums in Theorem V.3.2 of
Labesse, *Stable twisted trace formula, elliptic terms* (2004), p. 527. The setting is
the one of `PairExpansionStatement`. $F$ is a number field and $G$ is connected
reductive. $D$ is a twisted inner form for the quasi-split chart $L$. The rational
chart origin is quasi-semisimple (`IsQuasiSemisimple θ 1`) and `SplitRegular θ` holds.
For every compact set $\Omega\subset G(\mathbb A_F)$ the statement gives a finite set
$Q$ of geometric points of `L.group` with the following property. Let $q$ be a point
of `L.group` with an elliptic model `M : StableModel L q` (`M.Elliptic`), a torus
resolution `R` and an enlargement `P`. Suppose some $z$ in the positive split centre
`positiveTwistedCentre θ` and some $\delta\in G(\mathbb A_F)$ satisfy
$z\delta\in\Omega$ and `P.LocallyEverywhere D δ`, that is, $q$ is a special point and
$\delta$ has a transporter to $q$ in the sense of IV.2. Then
`D.StablyConjugateSpecial q r` holds for some $r\in Q$.

Labesse does not state this finiteness separately. His proof of V.3.2 rewrites the
sum of V.2.1 over stable rational classes using a sum over admissible pairs
$(\delta^*,\kappa^*)$. To justify summability over individual pairs, one can bound
the stable classes of special points with a nonzero $O^{\kappa^*}_{\delta^*}(f^0)$.
By the definition of the integral on p. 526, if it is nonzero then there is a point
$x$ of $A(\mathbb A_F,\delta^*,L)$ with $f^0(\delta_x)\ne 0$. Hence
$f(z\,\delta_x)\ne 0$ for some $z$ in the split centre. The finiteness statement
uses this compact-support criterion and does not assume a rational preimage.
The vanishing of a sum over $\kappa^*$ in V.3.1, when there is no rational preimage,
does not give vanishing of the individual integrals. Bounding only the classes
with rational preimages would not control the other terms.

The hypothesis is stated with `LocallyEverywhere`, the existence of a transporter. It
therefore does not depend on the choices made in `Enlargement.endpoint`. The
hypothesis only needs to hold for one model, resolution and enlargement of $q$.

## Summability over individual pairs

`Enlargement.Volume.orbital_eq_zero` shows that the integral of `SpecialOrbital`
vanishes when the test function vanishes at every endpoint. This holds because
`norm_integrand` identifies the norm of the integrand with that of the test function
at the endpoint. `PairExpansion.exists_of_term_ne_zero` assumes `SpecialSpaceStatement`.
For any measure `dz` on the split centre, a nonzero term of a pair for
`fixedAverage dz f` then yields $z$ and $\delta$ as above with $z\delta$ in the
closed support `tsupport f`. A nonzero term has a nonzero integral, hence a point of
the special space where $f^0$ does not vanish at the endpoint. As $f^0$ is an
integral over the split centre, some translate of the endpoint lies in the support
of $f$. Descent (`locallyEverywhere_iff`) shows that the endpoint satisfies
`LocallyEverywhere`.

`PairExpansion.finite_classes` applies `SpecialFinitenessStatement` with
$\Omega$ = `tsupport f`, which is compact when `f` has compact support. The
theorem also uses `ConnectedEnlargementStatement` and the measures of
`PairExpansion.Comparisons`. Every special point of the finite set $Q$ receives a
`SpecialData`. Every class in `PairExpansion.Classes` that carries a pair of the
system with a nonzero term is the class of one of these finitely many data.

`PairExpansion.summable_block` gives summability within one class. It starts from
an elliptic `X : SpecialData D` and summability of its character series over the
matching characters, the first assertion of V.3.1 in `Comparison`. Let $B$ be a
representative of the system in the class of $X$. Choose an identification of the
base of $B$ with $X$. Transport of the character of $B$ along it then gives a
character at $X$ (`carries_exists`) with an equivalent pair. This character matches
$\omega$ by `matches_of_equivalent`. The resulting map from the representatives to
characters is injective, because the system contains a single representative of each
equivalence class. The orbital integrals of equivalent pairs agree (`orbital_eq`).
Dividing by the natural number `pairIndex` does not increase the norm, also when it
is zero. So the terms of the class are dominated by a subseries of the norms of the
character series. A summable complex series is absolutely summable, so the subseries
converges. `PairExpansion.summable_above` extends this to every class, which is empty
or contains a representative with elliptic base.

`PairExpansion.summable_pairs` partitions the system by classes (`summable_partition`
applied to the norms). The series of norms is summable within each class, and its
sums vanish outside the finite set of `finite_classes`. Hence the series over the
individual pairs is absolutely summable.

## Theorem V.3.2 from its inputs

`PairExpansion.Inputs` collects `PairExpansion.Comparisons`,
`SpecialPrenormStatement`, `ConnectedEnlargementStatement`,
`RationalTransportStatement`, `SpecialComparisonStatement`,
`EllipticClassesStatement`, `PrestabilizationStatement`, `SpecialSpaceStatement`
and `SpecialFinitenessStatement`. `PairExpansion.of_inputs` derives
`PairExpansionStatement` from them. Pair systems exist by `exists_system`.
`SpecialComparisonStatement`, applied to $f^0$ with the Haar measure on the split
centre, gives the summability at each elliptic special datum. With
`summable_pairs` this gives the summability in the statement. The expansion then
follows from `expansion_of_summable` together with the theorem `prenorm`, which
proves `PrenormStatement`. This file does not prove the statements collected in
`PairExpansion.Inputs`.
