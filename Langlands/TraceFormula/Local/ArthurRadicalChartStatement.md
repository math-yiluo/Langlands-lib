# Filtered exponential coordinates on the fixed radical

`ArthurRadicalChartStatement` concerns a twisted Levi chart over a
nonarchimedean local field $F$ of characteristic zero, with affine ambient
and Levi groups locally of finite type. Write $R$ for the radical,
$s$ for a twisted Levi point and $K$ for the rational points of the neutral
centralizer of its image $j(s)$. Put $U=R(F)\cap K$ inside $K$, and let
$S$ be the fixed subspace of the twisted action of $s$ on $\operatorname{Lie} R$.

There exist a linear isomorphism $e:F^d\to S$, a homeomorphism
$E:F^d\to U$ and a natural number $N$ with the following properties.

* $E(0)=1$ and $E(-x)=E(x)^{-1}$. The pushforward of any additive Haar
  measure under $E$ is a Haar measure on $U$.
* Let $i$ denote $e$ followed by the inclusions into the radical and
  ambient Lie algebras. In every $n$-dimensional matrix representation
  $\rho$ of the ambient group, $A=d\rho(i(x))$ satisfies $A^n=0$ and
  $\rho(E(x))=\sum_{0\le r<n} A^r/r!$.
* Suppose $j(y)=b\cdot j(s)$ for a twisted Levi point $y$ and an ambient
  rational point $b$ fixed by the twisted adjoint action of $j(s)$. The
  inverse action of $y$ on the radical Lie algebra induces a linear map
  $B$ in the coordinates $e$. Then $E(Bx)=b^{-1}E(x)b$ in the ambient group.
  There is a decreasing $B$-stable filtration $W$ of $F^d$ with $W_0=F^d$
  and $W_N=0$. If $m(x,y)=E^{-1}(E(x)E(y))$ and $z,t\in W_k$, then
  \[
    m(x+z,y+t)-m(x,y)-(z+t)\in W_{k+1}.
  \]
  The filtration can depend on the action. Its length bound and the
  exponential coordinates are common to all the actions in this assertion.

This is an auxiliary result for the radical change of variables in
Arthur, *The local behaviour of weighted orbital integrals*, §6,
pp. 251–252, (6.2)–(6.4), applied to the setting of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186, formula (2). The formulation uses the unitriangular
exponential for $R$ restricted to the fixed Lie space. The filtration
controls products after perturbing both factors and makes its length
bound explicit in the quantifier order. This file states the result
without asserting convergence of the perturbation sum.
