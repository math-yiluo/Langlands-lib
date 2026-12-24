# Comparing normalized products

`factorProduct` proves [FactorProductStatement](FactorProduct.md), the
product calculation of Arthur, *A stable trace formula I. General
expansions*, §9, pp. 119–125. All factors here are units, since the
calculation takes place on matching pairs.

`FactorProduct.value_eq` exchanges the product over $V$ with the product
over the three types I, II, $\mathrm{III}_2$. The rational product formula
for each type turns the inverse base point product into an outside product.
At each outside place, division by the compact normalization cancels II
and $\mathrm{III}_2$, leaving the quotient of the two splitting factors
times the inverse absolute $\mathrm{III}_1$. The full value is thus the
product of the common numerators, the changes of splitting and (9.8).
By `OutsideComparison.eq` we may compute both changes of splitting on an
alternative pair from the common Levi, where they agree.

For (9.13), `AdelicComparison.eq` evaluates the product of the inverse
first class and the second class using the two naturality laws. This gives
$d_1^{-1}d_2$. Multiplication by the inverse of the original outside
product and by $d_2^{-1}$ gives the required identity.
`LocalComparison.eq` uses [relativeComparison](RelativeComparisonProof.md)
at each place of $V$. Multiplying gives the inverse character times the
original relative product times the intermediate relative product.
Substituting (9.13) cancels the intermediate product against the change in
outside and adelic factors. This proves the comparison for (9.8), hence
also for the full value.
