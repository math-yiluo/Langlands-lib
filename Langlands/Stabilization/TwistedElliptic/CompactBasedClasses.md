# Rational classes for an automorphism preserving a minimal pair

This module uses the height argument of [`ClassFinitenessProof`](../../TraceFormula/GeometricKernel/ClassFinitenessProof.md) for rational twisted semisimple points. It works with the full set of simple roots and uses [`CompactLeviBound`](CompactLeviBound.md) to control the rational Levi factor. The hypotheses of `finite_based` require a maximal split torus with generic cocharacter whose minimal parabolic and minimal Levi are preserved by $\theta$.

## Separating the central translation

For $z\in A_G$, $p\in G(F)$ and $x\in G(\mathbb A_F)$ suppose

$$z x^{-1}p\theta(x)\in\Omega.$$

Choose $w\in A_G$ with $H_G(w)=H_G(x)$ and write $x=wy$. Then $y$ has height zero. The displayed element is $(zw^{-1}\theta(w))y^{-1}p\theta(y)$. The first factor is in $A_G$. The second has height zero by the product formula and functoriality of the character logarithm. `reduce_centre` applies `compact_remove` to place the second factor in a compact set independent of $p,z,x$.

## From Siegel support to a rational conjugator

The covering `iwasawaSiegelCovering` writes the norm-one conjugating point as $g y$ with $g\in G(F)$ and $y$ a norm-one point of the full Siegel set. Put $d=g^{-1}p\theta(g)$. Then $d$ remains twisted semisimple.

`finite_siegel` uses `siegelSupport_rational` with the radical insertion and central multiplier both equal to one. A uniform lower bound for the simple-root heights comes from the sum of the absolute values of the simple roots on the chamber parameter. There is $c>0$ bounding the absolute difference of successive root heights along every orbit of the based permutation $\sigma$. Also, if every root outside $J$ has height greater than $c$, then $d\in P_J(F)$.

`bounded_orbits` retains the orbits meeting a root of height at most $c$. Every root in their union $J$ has height at most $(1+\operatorname{ord}(\sigma))c$, by iteration of the difference bound. All omitted roots have height greater than $c$, and the parabolic and Levi indexed by $J$ are stable. `rational_factors` takes the limit along the defining cocharacter of $P_J$ to write $d=mn$ with $m\in M_J(F)$ and $n\in N_J(F)$.

By `finite_siegel_levi`, only finitely many $m$ occur for each $J$. There are finitely many orbit subsets. For each $m$ take its unique rational quasi-semisimple part $s$ from `existsUnique_semisimplePart`. Since $d$ is its own quasi-semisimple part, `leviSemisimpleConjugacy_of_unique` yields $d=q^{-1}s\theta(q)$ with $q\in N_J(F)$. The conjugator $qg^{-1}$ gives $p=(qg^{-1})^{-1}s\theta(qg^{-1})$, which proves `finite_based`.
