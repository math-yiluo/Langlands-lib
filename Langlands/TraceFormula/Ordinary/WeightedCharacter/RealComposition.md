# Composition with a real measure factor

For a real normed space $E$ let $z:E\to X$ be a parameter map. Let $V,W,S$
be normed complex spaces, with $V$ nontrivial. Consider linear maps
$P:V\to W$, $Q:W\to S$, $R:V\to S$ defined on respective subsets of $X$,
and maps in the reverse directions with their own domains. Suppose all
three pairs have `RealNormalization` over $E$. Denote their multipliers by
$p,q,r$, weights by $a,b,c$ and isometries by $U,T,N$ respectively.

`RealCompositionStatement` requires that the three forward maps are
simultaneously defined at $z(x)$ for a dense set of $x$ and that on the
whole common domain over $E$,
$$
 Q(z(x))P(z(x))=kR(z(x))
$$
for a fixed real number $k$. Then $c=k^2ab$ on $E$ and there is a single
$\varepsilon\in\{1,-1\}$ such that, everywhere on $E$,
$$
 kpq=\varepsilon r,\qquad TU=\varepsilon N.
$$
In particular the relative shifts of the two isometries agree even over
parameters where an unnormalized operator may be undefined.

This is a derived comparison for the scaling in distance-additive
composition, where quotient Haar measures can introduce a positive
constant as in `exists_continuedPair_comp_smul`. The reason a single sign
suffices is that the isometries are strongly continuous on the entire
connected parameter space, including the zeros of the real multipliers.
