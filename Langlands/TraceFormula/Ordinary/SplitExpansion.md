# The split sum and the discrete part of the invariant expansion

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 39–40, 45–46 and 48–50, equations (3.5)–(3.6) and
(3.11)–(3.16), uses two orders of summation. In `splitSum` the first
Levi $M$ indexes the spherical global discrete classes $\sigma$.
An intermediate Levi $M\subseteq K\subseteq N$ contributes the integral
of the discrete coefficient of $\sigma$, the evaluated outside factor
$r_M^K$, and the weighted character $J_K^N$ on the induced class of $K$.
The integration variable is the twist of $M$ modulo the twists from $K$.
This is the expression after splitting and integrating along the fibres,
with the intermediate sum still inside the sum over global classes.

Assume the hypotheses of `OrbitEstimate` for each weighted test on each
intermediate group. `summable_splitTerm` transfers the norm estimate to
the spherical global indices by `orbitEquiv`. `integral_intermediate`
applies `OrbitEstimate.integral_spherical` to evaluate the integral
against the full coefficient $a^K$ and measure on $K$. In `splitSum_eq`
the absolute bound permits moving the finite sum over $K$ out of the
series. Interchanging the finite sums then uses

$$
\frac{|W_0^K|}{|W_0^N|}\frac{|W_0^M|}{|W_0^K|}
 = \frac{|W_0^M|}{|W_0^N|}.
$$

If the projected $J_t$ on all Levis equals the given split expression,
`weighted_expansion` obtains (3.15) and `invariant_expansion` gives
(3.13) by the finite subtraction of `LevelExpansion`. Under the orbit
estimates alone `invariant_absolute` proves integrability of the product
of the norms of the coefficient and invariant character. Deriving the
split expression from (3.14), including the operator and contour
identifications, and establishing the orbit estimates are separate
hypotheses here.

For $M=K=N$, the outside ratio is one, the measure has mass one and
the induced class is the original local class almost everywhere.
`splitTerm_self` computes this integral. When the norm-one lift is
estimated and the character on the lift agrees with the local ordinary
trace, `discrete_part` identifies the sum with the component's projected
`discreteAt`. `unitary_split` separates it from the proper inductions
inside (3.16). Finally `invariant_split` adds the proper invariant
weighted terms. `componentTest_heq` verifies that the discrete trace
uses the same projected test after transport to its copy of the level.
