# Evaluating the dual class on total Weil cycles

This is the integral chain calculation dual to `MarkedClass`. It gives
tests for the vanishing of the obstruction in the comparison of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §§7.1–7.2, with
Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3.

For a morphism $f:R\to S$ put $X=X_*(S)$ and $Y=X_*(R)$. The group
`WeilChain.Chains` consists of a finite sum of bar generators $[w,x]$
with $w\in W$ and $x\in X$, together with a vertex $y\in Y$. The bar
part is the direct sum of copies of $X$ indexed by $W$. We use additive
notation for these lattices here and multiplicative notation for the
total chain group in Lean.

For $p:W\to\Gamma_F$, `TorusDual.differential₁` sends a chain to

$$
\sum_w (p(w)^{-1}x_w-x_w)+ f_* y \quad\text{in } X.
$$

The inverse in this formula comes from the action on a dual torus
point by precomposition. `ChainCycles` is the kernel of this map.
`WeilChain.evaluate` sends a pair of cochains $(a,b)$ and a chain to

$$
\prod_w a(w)(x_w)\cdot b(y).
$$

The implementation uses the universal property of finitely supported
functions to extend the evaluations on each summand. The formulas on
generators give `evaluate_boundary`, which says that evaluating a
boundary of $t$ amounts to applying $t$ to the differential.

Conversely, a complex character of the chain group that kills the
kernel factors through the quotient by that kernel. The quotient
embeds in $X$. Divisibility of $\mathbb C^\times$ gives an extension
$t$ to $X$ by `Topology.exists_complex_character_extension`. Evaluating
on the bars and vertices separately identifies the original pair with
the total boundary of $t$. This proves `classOf_eq_one_iff_evaluate`
and identifies the kernel of `onCycles`. Passing to the quotient
gives the injective `TorusDual.pairing` from continuous degree-one
classes to complex characters of total cycles.

`pairing_bar` applies to a cocharacter fixed by the given Weil element,
and `pairing_vertex` to a cocharacter in the kernel of $f_*$. The
injectivity assertion uses **all** total cycles, including those in
which the two contributions to the differential cancel each other.
It requires no comparison of the cycle group with adelic classes.
