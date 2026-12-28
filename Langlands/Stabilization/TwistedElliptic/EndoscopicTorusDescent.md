# Toral descent for a special point

Let $F$ be a field of characteristic zero, $L$ a quasi-split chart with
group $G^*$ and twist $\theta^*$, and $D$ a twisted inner form as in
`InnerForm`. Fix an `EndoscopicTorus` $Y$ of $L$ with torus $T$ and a
geometric point $x$ of $T$. Write $q=Y.\mathrm{incl}(x)$.

`EndoscopicTorusDescentStatement` asserts that if $q$ belongs to a
special $L$-pair for $D$, then for each $\sigma\in\mathrm{Gal}(\bar F/F)$
there is $a\in T(\bar F)$ such that, identifying $a$ with its image,
$$
\sigma(q)=z_\sigma a^{-1}q\,\theta^*(a).
$$
Here $z_\sigma$ is `D.z σ`. The quantifier on $a$ is inside the
quantifier on $\sigma$. No compatibility among these choices is asserted.

This statement isolates the descent equation in `EndoscopicPairStatement`.
Over a number field, `X.special` supplies the hypothesis after rewriting
by `Y.incl x = X.point`. Neither ellipticity nor the auxiliary resolution
and volume of `SpecialData` enter the equation.

The motivation is Labesse, *Stable twisted trace formula: elliptic
terms*, Definition III.4.3 and Lemma III.4.4 on p. 504, applied to
the conorm of §IV.3. The inner action of the special cochain can be
removed by a member of the stable centralizer. It suffices for the
remaining factor to belong to $T(\bar F)$, as in
`EndoscopicTorus.rational_of_descent`. This formulation extends that
consequence to characteristic zero using the geometric centralizer
condition, without a claim about the full cochain factorization.
