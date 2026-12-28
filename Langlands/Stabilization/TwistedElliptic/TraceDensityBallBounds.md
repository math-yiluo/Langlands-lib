# Averaging translates of a chart neighborhood

The singleton tubes of `TraceDensity.Chart` inside the subgroup are
images of coordinate balls. To estimate their Haar measures one can
average translates over a fixed part of a local chart. The following
bounds isolate the measure calculation from estimates for the local
group law.

Let $E$ be a normed additive group with additive Haar measure $\nu$,
and let $G$ be a second countable topological group with left invariant
measure $m$. Use Borel measurable spaces and assume both measures are
s-finite. For open $U\subset E$ and $W\subset G$ and a function
$f:E\to G$ continuous on $U$, `translates` is the open set

$$
Q(U,W)=\{(x,g): x\in U,\ f(x)^{-1}g\in W\}.
$$

Every section at $x\in U$ has measure $m(W)$ by left invariance. Thus
`translates_mass` gives $(\nu\times m)(Q(U,W))=m(W)\nu(U)$.

Take $D\subset E$ with open image $f(D)$. Integrate in the opposite
order to get the two bounds.

* In `ball_lower`, suppose that for every $y\in D$, the section of
  $Q(V,W)$ at $f(y)$ contains the ball $B(y,l)$, with $V$ open and
  $f$ continuous on $V$. Translation invariance of $\nu$ gives
  $\nu(B(0,l))m(f(D))\le m(W)\nu(V)$.
* In `ball_upper`, suppose $f$ is injective on $D$ and for all $x\in U$
  and $z\in W$ there is a $y\in D$ with $f(y)=f(x)z$ and $x\in B(y,h)$.
  Then the sections of $Q(U,W)$ vanish outside $f(D)$. At $f(y)$ with
  $y\in D$ injectivity forces the section to lie in $B(y,h)$. This gives
  $m(W)\nu(U)\le\nu(B(0,h))m(f(D))$.

Both inequalities concern extended nonnegative masses and require no
division or finiteness of the particular volumes.
