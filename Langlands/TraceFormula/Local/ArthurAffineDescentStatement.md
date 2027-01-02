# Affine integration in the twisted Arthur sum

`ArthurAffineDescentStatement` concerns the perturbation sum of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2 (2). The field is nonarchimedean local of characteristic
zero, in universe zero. Fix Arthur data satisfying `HasAdjointWeights`,
a Jordan decomposition, correction data, a point centralizer and the
quotient measure for its neutral stabilizer. The approach filter at the
identity off the root walls is nontrivial.

Let $U$ be the intersection of the reference unipotent radical with
the neutral ambient centralizer of the semisimple part. There is a chart
$D:F^d\to U$ which is a homeomorphism, carries negation to inversion
and has polynomial matrix entries in every algebraic matrix
representation of the ambient group. There is a finite index set
$\alpha$ and an additive Haar measure $dz$ on $F^{\alpha\sqcup[ d ]}$,
where $[d]$ indexes the $d$ coordinates.

For each continuous complex twisting character and Schwartz–Bruhat
test, the sum is eventually equal to

$$
 \sum_{k\in\Lambda}\int \varphi_k(z)\,
   W_Q(t,D(v_k(t,z))Y_k)\,dz .
$$

Here $\Lambda$ is finite, the $Y_k$ are fixed ambient group points,
and $W_Q$ is `ArthurData.correctedWeight`, the full Levi sum of
correction coefficients times weights. The fixed complex tests
$\varphi_k$ are measurable, bounded and compactly supported. Each
integrand is eventually integrable. The vector $v_k(t,z)$ is polynomial
in $z$, the inverse restricted root characters $c_\beta=\beta(t)^{-1}$,
and $(1-c_\beta)^{-1}$. The affine variables combine orbit and radical
coordinates, and the coefficient of each term is absorbed in its test.

This reduction follows by applying `ArthurConjugatorStatement` to the
translated polynomial unipotent families in `ArthurRaoDescentStatement`
and absorbing the Rao density into the compactly supported tests. It
implements the change of variables motivated by Arthur, *The local
behaviour of weighted orbital integrals*, §6, pp. 251–252. Convergence
still requires control of the corrected weight as $t$ tends to $1$.
