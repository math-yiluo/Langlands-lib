# Polynomial dependence of the corrected weight

`ArthurPolynomialWeightStatement` concerns the pointwise corrected weight
in the perturbation formula of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.2, pp. 185–186. It isolates
the polynomial calculation used to express a corrected weight in terms
of logarithms, as in Arthur, *The local behaviour of weighted orbital
integrals*, §6, pp. 251–252.

Fix Arthur data, a Jordan decomposition and the rank-one correction data.
For every restricted root $\alpha$, let

$$
 \sigma_\alpha =
  \sum_{\substack{\beta\ \text{indivisible in the correction data}\\
                   \beta|_a=\alpha}}
  \operatorname{pr}_a(\rho^{\mathrm{Art}}(\beta,u)\check\beta).
$$

Assume that $\sigma_\alpha$ is a real multiple of $\alpha$ for each
nonzero restricted root of the ambient arrangement. Set
$b_\alpha(t)=|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$.
For any fixed offsets $U_P\in a$ and directions $Y_{P,\omega}\in a$
indexed by a finite set $\Omega$, there is a single complex polynomial
$f$ in variables indexed by $\Omega$ of total degree at most
$\dim_{\mathbb R}(a\cap\mathfrak a_G^\perp)$ with the following property.

At a group point $g$, let $H_P$ be its chamber heights in $a$ up to
a common translation. Assume that their orthogonal projections to each
larger Levi space give the corresponding heights of $g$ up to a translation
common to that Levi. This is required for every chamber $P$ containing
the given face of the larger Levi. If $t$ and real coordinates $x_\omega$
satisfy, for some common $z\in a$ and all chambers $P$,

$$
 H_P-\frac12\sum_{\alpha\in\operatorname{restrictedRoots}(a,P)}
       \log b_\alpha(t)\,\sigma_\alpha
     =z+U_P+\sum_\omega x_\omega Y_{P,\omega},
$$

then `ArthurData.correctedWeight` at $(t,g)$ is $f(x)$. The identity
uses Lean's convention $\log 0=0$ even on the walls.

The sign and half factor come from the product of the correction at half
the spectral parameter with the family $\exp(-i\Lambda(H_P))$.
Grouping prime coefficients and using the homogeneous term of the
chamber sum gives the degree bound. This is an algebraic implication.
It does not assert that compatible height projections or a particular
list of logarithmic coordinates exist.
