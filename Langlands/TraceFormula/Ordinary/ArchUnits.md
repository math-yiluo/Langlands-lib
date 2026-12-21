# Real and complex units as central factors

These examples apply the central convention of Arthur, *A stable trace
formula I*, §1, pp. 13–14 of the retained PDF, to the multiplicative
group and to products. They use the inverse character throughout.

## The full unit group

For an `RCLike` field $K$, in particular $\mathbb R$ or $\mathbb C$,
`ArchTorus.unitsGroup` gives a real reductive realization of $K^\times$
in $K$. The adjoint is conjugation. Indeed $\bar x x=\|x\|^2$ and its
real regular trace is $[K:\mathbb R]\|x\|^2$, strictly positive for
$x\ne 0$. The unit embedding is the identity and the algebraic hull
is the full unit group, as in the full matrix algebra construction
`RealReductive.glReal`. The low-priority module topology instance is
scoped to `ArchTorus`. `units_dense` applies the full-center continuous
equivalence of `ArchTorus` directly to this realization.

On $\mathbb R^\times$, `realSign` is $1$ on the positive half-line and
$-1$ on the negative half-line. Both pieces are open, so it is locally
constant. The resulting character `signCharacter` of the full subgroup
is continuous and nontrivial. The function
$$
 x\longmapsto \operatorname{sgn}(x)^{-1}
$$
is smooth since it locally agrees with a constant. It gives `signTest`
in the Hecke space and `signSchwartz` under the identity equivalence.
Its values at $1$ and $-1$ are $1$ and $-1$ respectively. The Schwartz
space is one-dimensional since the test is nonzero and every member is
its multiple by the value at $1$.

## The units as an extra factor

For any real reductive realization of $G$, `productUnits` gives the
real reductive structure on $G\times K^\times$. The kernel of the first
projection is central and nontrivial, as witnessed by $(1,-1)$.
Transport a character $\chi$ of $K^\times$ to this kernel using the second
projection. In `factorHecke` and `factorSchwartz` the law becomes
$f(g,zx)=\chi(z)^{-1}f(g,x)$. The first projection is a continuous open
surjection, so the Schwartz weights come directly from $G$. For this
product, `factor_dense_of` applies the two general archimedean density
statements assuming them and continuity of $\chi$. The preceding full
unit group calculation is unconditional.
