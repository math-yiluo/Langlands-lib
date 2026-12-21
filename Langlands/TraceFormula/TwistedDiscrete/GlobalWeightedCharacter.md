# Global weighted characters

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.9 (1), pp. 1200–1201, define a global weighted character for a Levi
space $\widetilde M$, unitary $\pi_V$ and quasi-automorphic $c^V$. In
`Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter`, `value μ r I`
is their scalar formula

$$
  \sum_{\widetilde L\in\mathcal L(\widetilde M)}
  \int_{i\mathcal A^*_{\widetilde M}/i\mathcal A^*_{\widetilde L}}
  r_{\widetilde M}^{\widetilde L}(c^V_\lambda)\,
  I_{\widetilde L}^{\widetilde G}\!\left(
  \operatorname{ind}_{\widetilde M}^{\widetilde L}
  (\pi_V\otimes\lambda^{\widetilde L}),0,0,f_V\right)\,d\lambda^{\widetilde L}.
$$

The finite index type `Λ` and the family `Q l` carry the Levi indices and
imaginary quotients. Each `μ l` is the chosen quotient measure. The functions
`r l` and `I l` are the two displayed factors. The first depends only on the
projection to the quotient. In the second the shift inside induction uses
that projection, while the remaining parameter and height are both zero.
The formula takes the evaluated factors as input. The construction of the
representations, normalizing factors, measures and local invariant characters,
and the verification of their analytic hypotheses, lie outside this module.

## Convergence and continuity

`Converges` requires absolute integrability for every Levi term. For the
growth hypothesis in X.4.1, p. 1182, `WeightedL1 μ r N` uses integrability of
$r(x)/(1+\|x\|)^N$ on the integration space. Applying the growth hypothesis
on a full parameter space requires passing to the quotient. `RapidDecay μ I`
requires almost everywhere strong measurability and essential bounds on
$(1+\|x\|)^N\|I(x)\|$ for all natural $N$. This is a sufficient hypothesis
on the supplied local transform.

`converges_of_rapidDecay` chooses an order separately at each Levi and factors
the integrand into the integrable weighted factor and a bounded multiplier.
`WeightedL1.norm_integral_le` bounds each integral in norm by the weighted
mass times the matching bound for the multiplier. `value_congr` allows almost
everywhere replacement of the two factors. `value_add`, `value_smul` and
`value_sum` give the algebraic identities in the local transform, requiring
integrability for addition and finite sums.

`WeightedL1.pairing` gives a tempered distribution. For a Schwartz transform
the multiplier bound follows from $2^N$ times the supremum of the Schwartz
seminorms of orders $(k,0)$ with $k\le N$. This proves continuity of the
pairing by the seminorm criterion. When each local transform is a continuous
linear map from a common test space to the corresponding Schwartz space,
`distribution` sums the compositions with these pairings. `distribution_apply`
identifies its evaluation with `value`.
