# A fixed integral for the perturbation sum

`ArthurCompactDescentStatement` concerns a nonarchimedean local field of
characteristic zero, twisted Arthur data `X` with `X.HasAdjointWeights`,
a Jordan decomposition $\gamma=u\eta$, correction data $Q$, a model $C$
of the twisted Levi centralizer of $\gamma$, and a quotient measure $m$
for its embedded neutral rational points $Z$ in $G(F)$. Put $H=M_\eta(F)$
inside $G(F)$, $K=G_\eta(F)$, using neutral centralizers, and take $U$
inside $K$ by intersecting with the radical of the base parabolic chart.

The filter at $1$ within `offRootWalls` is nontrivial. We have $Z\le H$,
$U$ closed in $K$, a two-sided Haar measure on $H$ and an orbit measure
$m_1$ on $Z\backslash H$ with subgroup measure matching that of $m$.
The projection $H\to Z\backslash H$ admits a measurable section.

For each Haar measure $dn$ on $U$, continuous complex character $\omega$
on $G(F)$ and Schwartz–Bruhat test $f$, there are finitely many
translates $Y_j\in G(F)$ with positive real masses $m_j$. Write $A$ for
any measurable section as above, $r(v)=A(v)^{-1}u_0 A(v)$ for the
conjugate of the embedded unipotent part, and $s$ for `X.A.point J.s`.
Set

$$
 V(v,x,y)=\omega(A(v))\,f\big(y^{-1}(r(v)x)s\,\theta(y)\big)
$$

when $\omega$ is trivial on $Z$, and take $V=0$ otherwise. There are
compact sets $S\subset G(F)$, $D\subset U$ and $b\ge 0$, independent of
$A$, such that $|V(v,x,Y_j)|\le b$ and nonzero values require
$(r(v),x)\in S\times D$. Both $r^{-1}S$ and $r^{-1}S\times D$ have
finite measure for the corresponding measures, and the test factors are
integrable for $d\mu=dm_1\,dn$.

For each such $A$, eventually as $t\to 1$ off the walls, the products
in the following formula are integrable and the identity holds, with
$W_t(r,x,y)$ denoting `X.displacedWeight J Q t r x y`.

$$
 \operatorname{arthurSum}(t) = D^G(\eta)^{1/2}
    \sum_j m_j\,\omega(Y_j)
       \int W_t(r(v),x,Y_j)\, V(v,x,Y_j)\,d\mu(v,x).
$$

This is a reduction of the perturbation formula in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2 (2),
pp. 185–186, using the change of variables of Arthur, *The local behaviour
of weighted orbital integrals*, §6, pp. 251–252, following (6.2).
Keep the Levi corrections as coefficients while sampling the outer
variables. The determinant in `ArthurRadicalDiscriminantStatement`
cancels the inverse Jacobian in the displacement. The displacement map
expresses every element of $U$ as a commutator, so that the character
contributes only $\omega(Y_j)$ and the factor in $V$. The cutoff is the
one in `ArthurDisplacedSupportStatement` for the finite set of translates.
The result requires no proportionality condition on projected coroots.
It does not estimate $W_t$ uniformly or assert convergence of the sum.
