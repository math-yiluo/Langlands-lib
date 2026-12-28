# A regular action on translates

For a finite family $E$ of matrix polynomials, `space` is the complex span
on $G$ of all functions $x\mapsto p(xy)$ with $p\in E$ and $y\in G$.
The separated expansion of $p(xy)$ gives finite generation for each $p$,
and a finite sum suffices for $E$. Right translations $R_g f(x)=f(xg)$
preserve this space and satisfy $R_gR_h=R_{gh}$.

For fixed $x$ the function $g\mapsto (R_g f)(x)$ is regular by polynomial
translation on the generators and linearity. Point evaluations span the
dual space since their common kernel is zero and the space is finite
dimensional. This proves regularity of all coefficients. `matrix` uses a
finite basis and the endomorphism algebra equivalence with a matrix algebra
to obtain a general linear group representation with the same kernel.

When $E$ consists of left invariant equations defining a central subgroup,
centrality and invariance make each element of the subgroup act trivially.
Conversely evaluation at the identity of the untranslated generators shows
that any element acting trivially satisfies all the equations. This identifies
the kernel needed in the central quotient construction.
