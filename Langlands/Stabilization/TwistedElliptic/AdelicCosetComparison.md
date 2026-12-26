# Adelic cosets through a connected central enlargement

`AdelicComparisonStatement` is the comparison part of the second conjunct of
[`AdelicCosetStatement`](AdelicCosets.md), stated for an arbitrary group scheme
map $i:I\to G$ over a number field $F$ with $I$ smooth and affine. For every
torus resolution `R : TorusResolution i` and every connected central
enlargement `P : AdelicPair R`, the comparison `P.Comparison` holds: with
$B=\bar F\otimes_F\mathbb A_F$, the adelic points `AdelicCoset i` of
$I\backslash G$ are in bijection with the left cosets $A(B)x$ in $H(B)$
satisfying $x\sigma(x)^{-1}\in A(B)$ for every $\sigma\in\operatorname{Gal}(\bar F/F)$,
the bijection having graph `P.Presents`: $c$ corresponds to $A(B)x$ when
$g\in c(U)\iff j(g)x_U^{-1}\in A(U)$ for every $U\to\operatorname{Spec}B$ and
$g\in G(U)$. This is the connected computation of adelic points of
homogeneous spaces in Labesse (1999), §1.4, Proposition 1.4.1, pp. 24–25,
applied to the enlargement of Labesse (2004), IV.2, p. 513.

For $i=$ `stableι hG θ p` with $p\theta$ quasi-semisimple, this statement
together with [`AdelicEnlargementStatement`](AdelicCosetEnlargement.md) and
[`AdelicEndpointStatement`](AdelicCosetEndpoint.md) gives the conclusion of
`AdelicCosetStatement`.

## Why the comparison holds for every `i`

The fields of `AdelicPair R` already force the comparison. Since
$j^{-1}(A)=i(I)$, an $I$-coset $c$ in $G$ spans an $A$-coset $A\,j(c)$ in $H$;
over $B$ it has a representative $x$ once $A$-torsors over $B$ are trivial,
and then $g\in c(U)$ exactly when $j(g)x^{-1}\in A(U)$. Conversely, because
$Z\subset A$ and $Z\cdot j(G)=H$ fppf locally, every coset $A(B)x$ meets
$j(G)$ fppf locally, and a Galois-fixed one descends to an $I$-coset over
$\mathbb A_F$. None of this uses the stable centralizer itself.

## Sources

* J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
  Jussieu 3 (2004), 473–530, IV.2, p. 513.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque
  257 (1999), §1.4, Proposition 1.4.1, pp. 24–25.
