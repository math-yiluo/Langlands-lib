# Exponential description of the polynomial tangent space

`TangentExp.tangent_iff` proves that a matrix $V$ satisfies the
first-coefficient test `Tangent G V` for an algebraic subgroup $G$
exactly when $\exp(zV)$ lies in $G$ for every complex $z$. This is a
calculus lemma for the definition of roots in `SigmaStatement`.

For a polynomial $p$ the coefficient of $t$ in $p(a+tv)$ computes
the derivative along any differentiable curve of value $a$ and velocity
$v$. The proof uses polynomial induction and the product rule. Applied
at the identity this gives the necessary tangent condition, also for
a curve with real parameter.

`Stable.zero` isolates the analytic argument for any set containing
the identity whose vanishing ideal is preserved by the indicated
directional derivative. For sufficiency, differentiating a polynomial on matrices in direction
$MV$ at $M$ again gives a polynomial in $M$. If $p$ vanishes on $G$,
so does this new polynomial. Indeed, for each $g\in G$ apply the
tangent condition to $N\mapsto p(gN)$, and compare derivatives along
$\exp(tV)$ and $g\exp(tV)$ at zero. Iteration shows that all derivatives
of $z\mapsto p(\exp(zV))$ vanish at zero. This entire function is zero
by analytic uniqueness. Algebraicity now gives membership in $G$.
