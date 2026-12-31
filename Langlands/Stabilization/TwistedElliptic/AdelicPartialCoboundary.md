# Trivialization at almost all finite places

Let $G$ be connected reductive over a number field $F$ and write
$A=\mathbb A_F$, $K=\overline F$. For a locally constant crossed cocycle
$m:\operatorname{Gal}(K/F)\to G(K\otimes_F A)$,
`Adelic.crossed_partial_coboundary` gives one $w\in G(K\otimes_F A)$
such that
\[
 (w m_\sigma)_v=(\sigma w)_v
\]
for every $\sigma$ at all but finitely many finite places $v$. The
specializations here retain the full tensor product $K\otimes_F F_v$.
The exceptional places can be chosen independently of $\sigma$.

For an affine flat surjective cover $T$ of $\operatorname{Spec} A$ and
a scheme cocycle $\xi$ under a smooth affine group with geometrically
connected fibres, use the associated `CocycleTorsor`. It is smooth and
affine with geometrically connected fibres, and has a point $x$ over
$T$. Take $y$ from `exists_partial_section` and write $y=f\cdot x$ by
simple transitivity. On an affine test over a good completion and for
two maps $a,b$ into the cover, the two values of $y$ agree and
$x_a=\xi(a,b)\cdot x_b$. Freeness gives
$f_a\xi(a,b)=f_b$. `AgreeAt` expresses equality after pullback to every
such test. This proves `partial_coboundary`.

For a finite Galois extension $L/F$ in $K$, take the pullback of
$\operatorname{Spec} L$ to $A$ and the scheme cocycle `tensorCocycle`
associated to finite-level data. The test over $K\otimes_F F_v$ factors
through the completion by the second tensor projection. Thus agreement
on affine tests gives equality after specialization by naturality of the
base change equivalence. Evaluate on the map induced by $L\to K$ and
its Galois translate. `tensorCocycle_apply` and `points_translate`
give the displayed equation for the inflated cocycle, proving
`finite_partial_coboundary`. Finally `factor_cochain` gives a common
finite level for the argument and values of $m$, and
`crossed_of_inflation` verifies the crossed identity there.
