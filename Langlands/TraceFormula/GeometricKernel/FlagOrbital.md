# The flag integral on the adelic centralizer quotient

Let $H=G(\mathbb A)^1$, let $d$ be rational, and write $C$ for its full
$\theta$-twisted centralizer in $H$ and $\Delta=C\cap G(F)$. For measures
`M : OrbitalMeasures θ d` use counting measure on the rational subgroups,
the fixed Haar measure on $H$ and mutually compatible measures on $C$,
$\Delta\backslash C$ and $C\backslash H$.

`centralizerFlagWeight` is the integral
$$
 W_p(x)=\int_{\Delta\backslash C}\omega(c)\,w_p(d,cx)\,dc,
$$
where $w_p$ is `flagWeight`. `flagOrbitalFunction` descends the product
$W_p(x)\omega(x)\,\mathrm{average}(f)(x^{-1}d\theta(x))$ to $C\backslash H$.
`flagOrbitalFunction_mk` gives this formula at every representative under
transport of the parabolics and triviality of the character on rational
points. `flagOrbitalTerm` integrates this function over $C\backslash H$.

`flagIntegral_eq_orbital` proves integrability on the outer quotient and
equality with `flagIntegral` for a continuous character and continuous
compactly supported test, assuming integrability of the original product
on the rational stabilizer quotient. The proof applies `integral_weightedDescent`
to the equivariance of `orbitSummand` and rational invariance of `flagSummand`.
This argument uses the total Bochner integral for the inner weight. It does
not give separate absolute convergence of that weight at each $x$.

For `Regular θ`, `regularCentralizer_comm` lifts the adelic points through
the subgroup functor represented by the commutative regular model. Restricting
commutativity to $H$ supplies the compatible measures in `regularOrbitalMeasures`.
These constructions specialize integration in stages to the signed flag
expansion. They do not identify the weight with a fine Levi coefficient.
