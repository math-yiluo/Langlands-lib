# Multiplicity of a class under the identity component

This supplies the component-group normalization in the commuting-pair
argument of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8, Lemma 8.3, p. 59. Let $A$ be a matrix group and $y$ an
ambient matrix in the general linear group. Write $B=C_A(y)$ and
$C=C_{A^0}(y)$. Let $I$ index a list of conjugates of $y$ by elements of
$A$ representing exactly once every $A^0$-class in this $A$-orbit.

The image $M$ of $B$ in $A/A^0$ has kernel $C$. Since $B^0=C^0$, the
relative index formula gives $|\pi_0(B)|=|\pi_0(C)|\,|M|$ with orders
interpreted as natural cardinalities. For the chosen conjugators $x_i$,
`coset` identifies membership of $x_i y x_i^{-1}$ in the $A^0$-class
of $aya^{-1}$ with equality $\bar a=\bar x_i m$ for some $m\in M$.
The map $(i,m)\mapsto\bar x_i m$ is therefore bijective onto $A/A^0$.
Combining these facts gives `count`.

For algebraic $A$, the component orders are finite and nonzero. The
constant on the connected centralizer is invariant under transport by
the quotient law, and component orders are unchanged by conjugation.
Consequently `weight` gives

$$\frac1{|\pi_0(A)|}\sum_{i\in I}
 \frac{\sigma(C_{A^0}(x_i y x_i^{-1})^0)}{|\pi_0(C_{A^0}(x_i y x_i^{-1}))|}
 =\frac{\sigma(B^0)}{|\pi_0(B)|}.$$
