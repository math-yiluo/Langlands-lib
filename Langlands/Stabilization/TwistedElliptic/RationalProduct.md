# Multiplication by the base factorization

`rationalProductReduction` proves `RationalProductReductionStatement`.
It implements the multiplication step of the comparison in IV.2.1 of
Labesse, *Stable twisted trace formula, elliptic terms*, using the
hypotheses in `RationalMatching`.

Write $x=\pi(X)t$, with discrepancy $\pi(k_\sigma)s_\sigma$. Choose a
match $t'$ of the toral part. Then $Y=\pi(E X)t'$ matches $x$, where
$E$ denotes the corresponding map on each cover. Thus $Yy_0$ satisfies
`Corresponds`. Write $d_\sigma$ for the discrepancy of $y_0$.
By the twisted Galois condition and the compatibility on covers,

$$
 \pi(E k_\sigma)^{-1}Y
  (d_\sigma\sigma(Y)d_\sigma^{-1})^{-1}
$$

matches $s_\sigma$. Here compatibility on the stable cover follows from
the commuting square for the lift to the ambient cover. `stable_factor`
expresses this point as a stable torus point $s'_\sigma$. Its displayed
image is locally constant by the factorization of $d_\sigma$ and local
constancy of the orbit of $Y$. Injectivity of the inclusion implies local
constancy of $s'$.

Use the base factorization `O` for the twist and the central cochain.
The product has toral factors $t'O.t$ and $s'_\sigma O.s_\sigma$.
The two cover factors are the images of the original factors times
the corresponding factors of `O` acted on by $t'$ and $s'_\sigma$.
`point_mul` and `stable_mul` verify the equations by projecting lifted
conjugations. The central cochain commutes with the stable subgroup by
`enlargementCentre`. The same commutation gives `residual_mul`, so
composition of lifted actions gives all three action identities of
`Product`. Finally, the quotient of $t'$ is prescribed by matching,
its class is the prescribed transport by `Induces`, and the contribution
of `O.t` is trivial on classes by hypothesis.
