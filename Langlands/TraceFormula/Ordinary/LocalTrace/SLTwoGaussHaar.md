# Haar measure in Gauss coordinates on SL₂

Let $F$ be a nontrivially normed locally compact field. Choose Haar measures
$dg$ on $G=\mathrm{SL}_2(F)$, $dt$ on the diagonal subgroup and $d\mu$ on the
additive field. The measure `gaussMeasure` is the image of $dg$ by the inverse
coordinates of `SLTwoGaussCell`. The theorem `gaussMeasure_eq` gives a scalar
$c\in\mathbb R_{\ge 0}$ for which this measure equals

$$c\,dt\,d\mu(x)\,d\mu(y).$$

Pushing it forward by $(t,x,y)\mapsto L(x)U(y)t$ recovers $dg$ by
`ae_gaussCell`. For a compact set of coordinates its mass is bounded by the
mass of its compact image in the group, since reconstruction holds almost
everywhere.

The translation identities in `SLTwoGaussCell` and the right invariance proved
in `SLTwoWeil` give invariance in $t$ and $x$. For $a=t_{11}$ in one-based
indexing, they give invariance under $T_v(t,x,y)=(t,x,y+a^2v)$.
To translate $y$ by $w$ select $v=w/a^2$ on each orbit.

Let $T$ be a jointly measurable additive action of $F$ on an s-finite measure
space $(X,\nu)$ such that every $T_v$ preserves $\nu$. For a measurable
parameter $b$ constant along orbits, `measurePreserving_orbitShift` proves
that $p\mapsto T_{b(p)}p$ preserves $\nu$. On $F\times X$ with additive Haar
measure in the first factor, perform four successive transformations. Apply
$T_{-v}$ to $p$, add $b(p)$ to $v$, apply $T_{v+b(p)}$ to the transformed
point, and subtract $b(p)$ from the first coordinate. Each transformation
preserves the product measure by the skew product theorem. Together they send
$(v,p)$ to $(v,T_{b(p)}p)$. Restricting the first coordinate to a compact ball
of positive finite mass gives the desired invariance on $X$.

The three translations now give left invariance for the direct product of the
torus with the two additive groups. Haar uniqueness on this second countable
locally compact group yields the displayed formula.
