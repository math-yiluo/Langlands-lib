# Interpolation of eigenmaps across collisions

`RGroup.WeylInterpolationStatement` gives a criterion for solving simultaneous equations
\[
 F_i(p)y=F_i(p)x_i(p) \qquad (i\in I)
\]
at **every** $p$ in an open subset $U$ of a finite-dimensional real parameter space $V$. Here $I$ is finite, $X$ is a finite-dimensional complex normed space, the $Y_i$ are complex normed spaces, and the rows $F_i(t):X\to Y_i$ are continuous complex-linear maps varying continuously on $U$. The individual choices $x_i$ are smooth on $U$.

The hypotheses describe a smooth complex-linear operator family $T$ on $X$ with smooth eigenvalues $\mu_i$ satisfying $F_i T=\mu_i F_i$. Smoothness for operators is taken after restriction to real scalars. Write $D$ for a product of imaginary multiples of nonzero real linear forms, allowing repetitions. Assume the following.

* There is a smooth complex-linear family $P$ on $X$ with $F_iP=F_i$. Where $D\ne 0$, vectors with identical rows have the same image under $P$.
* For each $i$ there is a smooth $c_i$ on $U$ such that $D=c_i\prod_{j\ne i}(\mu_i-\mu_j)$.
* On a dense subset of the part of each wall in $U$, the following holds at $t$. For each $i$ there is a function $y$ continuous at $t$ which solves all the equations with $\mu_j(t)=\mu_i(t)$ in a neighborhood of $t$. The set of such indices is fixed at $t$, even at nearby parameters where their eigenvalues separate.

This criterion combines polynomial interpolation with `WeylWallDivisionStatement`. Applying the factors $T-\mu_j$ to a vector multiplies row $i$ by the corresponding eigenvalue differences. The $c_i$ give a common denominator for interpolation. Near the indicated points of each wall, the coincident rows can be handled together before interpolating between different eigenvalues. Applying $P$ identifies the resulting solutions away from the walls, so that the quotient has the limits needed for smooth division. This formulation allows the $F_i$ to have only continuous dependence on parameters, as in fixed-vector models of intertwining operators.
