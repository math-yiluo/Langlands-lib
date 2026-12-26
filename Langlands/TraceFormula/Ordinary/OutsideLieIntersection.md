# Tangents of intersections of closed matrix subgroups

The ordered pair in the outside normalizing factor in Arthur, *A stable trace
formula I*, §3, p. 42 uses the Lie algebra of an intersection of dual radicals.
To compute it by intersecting weight spaces one needs the intersection identity
for the actual tangent construction. This module proves it in the complex
matrix model of `WeightedCharacters.matrixLie`, using closedness in the usual
topology on the general linear group.

`Adjoint.expGL` packages the matrix exponential with its inverse. Both entries
are continuous. For a complex velocity $X$ of a curve $c$ through the identity
in a closed subgroup $G$, `expGL_mem` proves $\exp X\in G$. Indeed, the
exponential has strict derivative the identity at zero. The inverse function
theorem gives a local logarithm at the identity with derivative the identity.
The curve $\ell\circ c$ then has derivative $X$ at zero and value zero there.
Its difference quotients at $1/j$ give
$$j\ell(c(1/j))\longrightarrow X.$$
For all sufficiently large positive integers $j$, exponentiating on the left
gives $c(1/j)^j\in G$. Continuity in the group and closedness give the claim.

`mem_matrixLie_iff_expGL` applies this argument also to every complex scalar
multiple of $X$. Conversely the curve $t\mapsto\exp(tX)$ has velocity $X$ at
zero. Membership of this curve in an intersection is equivalent to membership
in each subgroup, proving `matrixLie_inf` for closed $G$ and $H$. The result
uses complex velocities as in `matrixLie`, even if the closed subgroups are
not complex Lie subgroups.
