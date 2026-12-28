# The trace pairing on positive split central directions

`SplitTraceStatement` concerns an affine group scheme $G$ over a number field
$F$ with affine structure morphism smooth of relative dimension $d$. Let
$j:T\to G$ be a central morphism from a split torus, and let
$\rho:G\to\mathrm{GL}_N$ be a closed embedding. Write $B$ for
`weightedTangentPairing` from `WeightedFrame`. It takes the real algebra trace
of the matrix trace of $d\rho(X)d\rho(Y)$ over $F_\infty$.

Consider a smooth curve $c:\mathbb R\to G(F_\infty)$ through the identity at
zero. Suppose its extension by the finite identity lies in
`PositiveRealTorus.imageSubgroup` for every parameter. This is the image under
$j$ of the torus points for which every character has positive real scalar
idele value. Let $X$ be the velocity at zero in the smooth model.

* If every rational character of $G$ has zero logarithmic differential on
  $Y$, then $B(X,Y)=0$.
* If $X\ne 0$, then $B(X,X)>0$.

This is a geometric step in identifying the derivative dual to a height
coordinate. Its origin is the weight decomposition for a split torus.
Centrality makes each weight space invariant, so the corresponding determinant
is a rational character of $G$. The logarithmic derivative of that determinant
detects the real trace on the block. The velocity $X$ acts by a real scalar
on each block, which explains both assertions. The statement allows arbitrary
central morphisms and imposes no maximality condition on $T$.
