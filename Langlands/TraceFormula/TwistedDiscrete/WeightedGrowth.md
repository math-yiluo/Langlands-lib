# Weighted integrability in the descent formula

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1 (1), p. 1181, define scalar factors by descent. For a decomposition of
the character set into two parts, `GlobalWeightedCharacter.descent d a b`
forms the sum

$$
   \sum_i d_i\,a_i(\lambda)b_i(\lambda).
$$

Here $i$ indexes pairs of Levi spaces $(\widetilde L,\widetilde L')$ above
$\widetilde M$, $d_i$ is the descent coefficient, and the two functions
are the factors attached to the two parts and the corresponding Levis.
`weightedL1_descent` implements the general induction step in the growth
lemma on pp. 1182–1183. For every nonzero coefficient it assumes a weighted
integral for each factor and invariance of the two factors under translations
by respective subspaces $V,U$ spanning the full parameter space $E$.
In the indicated application these are the two Levi directions in
$i\mathcal A_{\widetilde M}^*$, whose sum is the whole space by the direct
sum criterion on the quotients. Common central directions are allowed.
The lemma concludes that the sum has some order of weighted integrability.
The rank-one estimates, the construction of the factors, the spanning
criterion for the particular coefficients and independence of the chosen
decomposition are outside this result.

## Proof and application

`WeightedL1.comp_equiv` transports the bound by a linear isomorphism in
finite dimensions. Uniqueness of Haar measure up to a scalar and the operator
norm bound suffice. All Haar measures in the result may be chosen separately.
`WeightedL1.prod` multiplies functions in independent variables and adds
the orders of the two weights, using the maximum norm on the product.

For a surjection $p:E\to F$ choose a linear splitting and use coordinates
$F\times\ker p$. `WeightedL1.of_surjective` passes the estimate for $s\circ p$
to $s$ at the same order by taking an integrable slice at some fixed kernel
coordinate $y$. The inequality
$1+\max(\|x\|,\|y\|)\le (1+\|x\|)(1+\|y\|)$ compares the weights.
`WeightedL1.comp_surjective` goes in the opposite direction using a weight
of order $1+\dim\ker p$ for the constant function in the kernel variable.

`WeightedL1.mul_of_invariant` uses the surjection $U\times V\to E$ given by
addition. Pulling back, slicing and using the invariances gives bounds for the
first factor on $U$ and the second on $V$. The product bound then descends to
$E$. `weightedL1_descent` takes a common order over the finite sum, using
zero at zero coefficients. Finally `converges_of_quotient` lets one use
full-space estimates directly for the global weighted character in X.4.9 (1),
pp. 1200–1201. It passes to each imaginary quotient and invokes
`converges_of_rapidDecay` with the local decay hypothesis.
