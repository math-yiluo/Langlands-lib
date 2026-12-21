# Restricted products of linear forms

Arthur's component products in *The Endoscopic Classification of
Representations*, §4.2, p. 174, (4.2.4)–(4.2.5), and the analogous
products in Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, §5.2, pp. 106–108, motivate the following elementary
extension lemma. It applies separately to the operator and transfer factors.

Let $Y$ index a collection of functions $f_y$ on $B$. At each index $j$ in
$I$, the local variable belongs to a nonempty set $V_j$ and $g_{y,j}$ is a
complex function on that set. Each $y$ has a finite set $T_y$ of exceptional
indices. Require that for every finite $t$ and every tuple of local values
$x$, some **single** point $a$ of $B$ has

$$ f_y(a)=\prod_{j\in t}g_{y,j}(x_j)\qquad (T_y\subseteq t). $$

In the adelic application this is evaluation with all coordinates off $t$
set to the identity. All the local tests there are basic off $T_y$, with
value one at the identity. Distinct labels may present the same function.

Suppose $L_j$ is a complex linear form on functions on $V_j$ such that
$L_j(g_{y,j})=1$ for $j\notin T_y$. `RestrictedProductFormsStatement`
asserts that a linear form $R$ on functions on $B$ exists with

$$ R(f_y)=\prod_{j\in T_y} L_j(g_{y,j}). $$

This is an algebraic extension. The prescribed values determine the
restriction to the span of the displayed functions. No continuity or
uniqueness outside that span is asserted. Local forms given on test
subspaces can first be extended by linear algebra.
