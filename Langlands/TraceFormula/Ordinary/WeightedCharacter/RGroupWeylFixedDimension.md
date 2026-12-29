# A dimension criterion using quotient maps on induced representations

`RGroup.WeylFixedDimensionStatement` combines the smooth compression of
normalized inductions with the finite-dimensional criterion
`WeylDimensionStatement`. Use a locally compact nonarchimedean group with
$G=PK$, $P=MN$ a semidirect decomposition with continuous Levi projection,
$P,N$ closed, and $K$ compact open. Take a smooth complex representation
$\pi$ of $M$ and a pointwise smooth family of unramified characters $\chi_t$
for a fixed system of continuous norm characters, indexed by a
finite-dimensional real normed space. Write $E$ for the normalized induction
of $\pi$ and $D_t$ for that of $\pi\otimes\chi_t$. For a compact open
$H\le K$ suppose $X=E^H$ is finite-dimensional. Compact restriction gives
charts $\kappa,\kappa'_t$ with a common target.

Consider finitely many linear maps $F_{i,t}:D_t\to\pi$ taking $D_t^H$
onto fixed subspaces $Y_i$ for all $t$. Assume that on an open neighborhood
$U$ of zero the following conditions hold.

* Every scalar evaluation of $F_{i,t}((\kappa'_t)^{-1}x)$ is continuous in
  $t$ for every fixed compact section $x$. The scalar tests are algebraic
  linear functionals on the space of $\pi$.
* On $D_t^H$ the map $F_{i,t}$ intertwines $T_t=c\,e_H D_t(g)$ with
  multiplication by $\mu_i(t)=a_i\exp(\mathrm{i}b_i(t))$. Here $g,c$ are
  fixed, $e_H$ is normalized averaging, $|a_i|=1$, and the real linear
  forms $b_i$ are each strictly maximal among the forms in some direction.
* When the numbers $\mu_i(t)$ are distinct, eigenvalues of $T_t$ on the
  common kernel in $D_t^H$ have modulus bounded by a fixed $\rho<1$.

Put $F_i^0(x)=F_{i,0}((\kappa'_0)^{-1}\kappa x)$ on $X$. Let $A$ be a
projective Weyl action of a finite group $W$ on a nonzero complex normed
space $L$, and take linear maps $J:X\to L$ and $e:L\to\pi$ with $eJ\ne0$.
Suppose a tagging map $w\mapsto i(w)$ and a set of indices $B$ satisfy

* $i(w)\in B$ exactly when $A(w)$ is scalar,
* $F_{i(w)}^0$ and $eA(w)J$ have equal kernels,
* $(F_i^0,F_j^0)$ maps $X$ onto $Y_i\times Y_j$ for $i\in B$, $j\notin B$.

Then some $x\in X$ has $eJx\ne0$ and $eA(w)Jx=0$ for all nonscalar
$A(w)$. Operators chosen by any section of the scalar quotient are
linearly independent and the dimension of the span of all the operators
is the order of that quotient.

This formulation lets one use fixed-vector results about Jacquet quotients
directly. The finite-dimensional target spaces can be recovered from the
ranges, without specifying norms on inducing representations.
