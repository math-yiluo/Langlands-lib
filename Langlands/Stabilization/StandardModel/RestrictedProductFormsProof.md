# Preserving linear relations in a restricted product

The theorem `restrictedProductForms` proves
`RestrictedProductFormsStatement` from the module
`Langlands.Stabilization.StandardModel.RestrictedProductForms`. The
argument is linear algebra over $\mathbb{C}$ and uses two private lemmas
in the namespace `RestrictedProductForms`.

## Reduction to a finite relation

By `extend` below it suffices to show that every finite linear relation
$\sum_y c_y f_y = 0$ among the functions $f_y$, with $c$ finitely
supported, gives $\sum_y c_y \prod_{j\in T_y} L_j(g_{y,j}) = 0$. Let $t$
be the union of the sets $T_y$ over the support of $c$. Since
$L_j(g_{y,j}) = 1$ for $j\notin T_y$, each product over $T_y$ equals the
product over $t$ (`Finset.prod_subset`). For a tuple $x$ of local values,
the evaluation hypothesis supplies one point $a$ of $B$ with
$f_y(a)=\prod_{j\in t} g_{y,j}(x_j)$ for every $y$ in the support.
Evaluating the relation at $a$ therefore gives
$\sum_y c_y\prod_{j\in t} g_{y,j}(x_j) = 0$ for every tuple $x$.

## Replacing evaluations by the local forms

`finite_relation` shows: if $\sum_{y\in s} c_y\prod_{j\in t}
g_{y,j}(x_j) = 0$ for every tuple $x$, then $\sum_{y\in s}
c_y\prod_{j\in t} L_j(g_{y,j}) = 0$. The proof is by induction on the
finite set $t$, adding one index at a time, for all coefficient families
at once. For $t$ empty the hypothesis at any tuple (the sets $V_j$ are
nonempty) is the conclusion. When $j$ is added to $t$, fix the coordinate
$j$ at a value $u$ (`Function.update`) and absorb $g_{y,j}(u)$ into the
coefficients. The induction hypothesis for the remaining indices gives,
for every $u$,

$$\sum_{y\in s}\Bigl(c_y\prod_{k\in t}L_k(g_{y,k})\Bigr)g_{y,j}(u)=0,$$

an equality of functions on $V_j$. Applying the linear form $L_j$ to it
gives the relation for $t\cup\{j\}$.

## Extension to a linear form

`extend` takes functions $f_y$ on $B$ and prescribed scalars $w_y$ such
that every finite relation among the $f_y$ holds among the $w_y$, and
produces a linear form $R$ with $R(f_y) = w_y$. It forms the two linear
maps `Finsupp.linearCombination` of $f$ and of $w$ on finitely supported
coefficients. By the hypothesis, the kernel of the first map lies in
the kernel of the second. So the second descends to a linear form on the
range of the first (`LinearMap.liftOfSurjective` applied to
`LinearMap.rangeRestrict`), which `LinearMap.exists_extend`
extends to all functions on $B$, because $\mathbb{C}$ is a field.
Evaluating at the coefficient vector `Finsupp.single y 1` gives
$R(f_y) = w_y$.
