# One scalar for the two standard intertwining composites

Let $P,Q$ be cocharacter parabolics in a connected reductive group over
a nonarchimedean local field, both with the prescribed centralizer $M$ as
Levi. Take a compact open $K$ giving the two Iwasawa decompositions.
The inducing representation $A$ is smooth and complex and comes with
`LeviNormalization` and an invariant positive Hermitian form. In particular
it is irreducible and square integrable modulo the specified split center.
Use the compact pictures $V,W$ for induction from $P,Q$ respectively.

Write $T(z)$ and $S(z)$ for the continued standard operators from $V$ to
$W$ and back, with the measures in `ContinuedPair`. Let $U$ be the
intersection of the two regular regions in the complex unramified
character torus of $M$. `CommonScalarStatement` asserts that there are
nonzero regular functions $a,b$ on the torus, with $b$ nowhere zero on
$U$, such that for every $z\in U$,
$$
 S(z)T(z)=\frac{a(z)}{b(z)}\,1_V,\qquad
 T(z)S(z)=\frac{a(z)}{b(z)}\,1_W.
$$
At unitary $z\in U$, this quotient is strictly positive real. There is
no assertion that $a$ is nowhere zero on all of $U$.

In the rational function field, `continuedCompositeRationalScalar`
equals the image of $a$ divided by that of $b$ for either order and
every normalized coefficient. For $ST$ this means any $v\in V$ and
linear functional $\ell$ on $V$ with $\ell(v)=1$. The analogous
condition on $W$ applies to $TS$.

This is a derived result. Generic irreducibility of induction provides
scalarity on an open set. `ContinuedIntertwiningScalar` extends the
scalar equations by rationality, and `StandardInductionScalarSymmetry`
compares their coefficients. The positivity implication in
`CommonRegularStatement` supplies nonvanishing on the common regular
unitary locus. The formulation permits intersecting unipotent radicals.
