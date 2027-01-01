# The radical conjugator as a rational function

`ArthurConjugatorStatement` concerns Arthur data over a nonarchimedean
local field $F$ of characteristic zero satisfying `HasAdjointWeights`.
Fix a Jordan decomposition $p=u s$. Let $U$ be the intersection of the
base radical with the rational points of the neutral ambient centralizer
of $s$, and write $N$ for its image in the ambient group. In the formulas
below we identify a point of $U$ with its image in $N$.

There is a homeomorphism $D:F^d\to U$ taking additive Haar measures to
Haar measures, with $D(-x)=D(x)^{-1}$. In each algebraic matrix
representation of the ambient group, the entries of $D(x)$ are
polynomials in $x$.

Let $O\subseteq F^\alpha$ for a finite index set $\alpha$. Consider a
family $r(z)$ of rational points of the neutral Levi centralizer of $s$.
Assume that on $O$ its images in the Levi are unipotent and its entries
in each algebraic matrix representation of the neutral Levi centralizer
are polynomial in $z$. Write $A$ for the ambient image of the central
parameter $\mathrm{cen}(t)$ and $B$ for the ambient image of $r(z)$.
For every $t$ off the root walls, $z\in O$ and $x\in F^d$, there is a
unique $n\in N$ satisfying
\[
 A(BD(x))=n^{-1}(AB)n.
\]
The value of `ArthurRho.conjugator` is $D(y)$, where a single vector of
polynomials $q$ works throughout this domain. Its evaluation is
\[
 y=q\big((c_\beta(t))_\beta,((1-c_\beta(t))^{-1})_\beta,z,x\big),
 \qquad c_\beta(t)=\beta(t)^{-1}.
\]
The index set consists of the integral characters $\chi_\alpha$ for
nonzero restricted roots, with repeated characters counted once.

The equation is Arthur, *The local behaviour of weighted orbital integrals*,
§3, (3.2), in the radical change of variables of §6, pp. 251–252,
following (6.2). The twisted setting is that of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186, formula (2). This auxiliary formulation uses the fixed
radical, its filtered exponential coordinates and the adjoint weight
hypothesis to specify allowed denominators. It makes no assertion that
the denominators are minimal or that a correction cancels the poles.
