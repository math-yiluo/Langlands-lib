# Ordinary partition of the relative diagonal

Fix a twisted upper index $U$, an ordinary lower index $Q$ and a truncation
parameter $p$. `Adelic.intervalSummand` is the product

$$
 W_{Q,U}(x)=F^Q(x,p)\sum_I a(Q,I,U;H_0(x)-p)\,K_I(x,x)
$$

of the ordinary Siegel indicator with the [interval kernel](IntervalDecay.md).
This internal definition extends the summand of the ordinary lower-parabolic
expansion of the full diagonal to an intermediate upper parabolic.
`intervalSummand_eq_zero` shows that $W_{Q,U}=0$ unless $Q\subseteq\Delta_U$.

Assume the compact factors agree with the Iwasawa compact, the Siegel sets
cover for the given $T_1$, and the relative Siegel partition holds. Assume
also that each kernel diagonal is invariant under its own rational parabolic.
`intervalExpansion` gives a threshold for all simple roots of $p$, independent
of $U$, the character, the test and the class set. Above that threshold,
each $W_{Q,U}$ is left $P_Q(F)$-invariant. At each $x$ the coset sums in

$$
 \operatorname{relativeDiagonal}_U(x)
 =\sum_{Q\subseteq\Delta}
   \sum_{\delta\in(P_Q(F)\cap P_U(F))\backslash P_U(F)}
      W_{Q,U}(\delta x)
$$

have finite support. The intersection in the notation permits summing over
all $Q$ with the same convention for zero terms.

## Proof

Write $S_I$ for the finite set of roots of $I$. For $Q\subseteq S_I$,
multiply `relativePiece` for $I,U$ by `relativePartitionCoefficient`
for $Q,S_I$. Set this product to zero otherwise. Summing the products
over $I$ gives $W_{Q,U}$ by the formula for `intervalCoefficient`.
The invariance follows from invariance of the Siegel indicator, the
ordinary root tests and `relativePiece_mul`.

For $I\subseteq U$ apply [tsum_nested_partition](NestedPartition.md)
to $P_Q(F)\le P_I(F)\le P_U(F)$ with $Q$ ranging over the subsets of
$S_I$. The upper function has finite support by `finite_relativePiece`.
The lower functions sum to one by the relative Siegel partition, whose
finite support also permits casting the integer sums to complex sums.
For $I\not\subseteq U$ the dual cutoff vanishes. Extending each sum by zero
to all subsets of $\Delta$, exchanging the two finite sums, then moving the
finite sum over $I$ inside the coset sum proves the formula. The support
of each final coset sum lies in a finite union of the supports just obtained.
