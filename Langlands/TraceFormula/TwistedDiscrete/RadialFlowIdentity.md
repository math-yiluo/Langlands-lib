# A geometric criterion for the radial identity

`BalancedHeightFlows` describes the right flows $c_i$ of the elliptic
frame at a given standard parabolic. For each adelic $g$ the parabolic
heights along $g c_i(s)$ must have the form
$$
 H(g c_i(s))=H(g)+q_i(s)v,\qquad q_i(0)=0,\qquad\sum_i q_i'(0)^2=1.
$$
The increments are twice continuously differentiable and must satisfy
`RadialPathBalance` on every automorphic, split-equivariant section. These
are geometric and first-order conditions on the sections.

`BalancedHeightFlows.radialPart` deduces `HasEllipticRadialPart` on every
affine path $p(t)=b+tv$ under the compactness and Iwasawa hypotheses of
the automorphic exponent decomposition and `HeightSectionAutomorphyStatement`.
To see the comparison, fix $t$ and $g$ and take the positive split element
$x$ with logarithm $p(t)-H(g)$. Write $S_b$ for `heightSection` at $b$
and $m(x)$ for the inverse half-modulus factor. The height increment
ensures that the very same $x$ translates the moving argument to its
moving height, so
$$
 (S_{p(t+q_i(s))}\psi)(g c_i(s))=m(x)\,\psi(xg c_i(s)).
$$
The finite family of exponents from `RadialHeightExponents` applies to
$u(a)=S_{p(a)}\psi$. The sections satisfy balance by fixed-height
automorphy and split equivariance. The chain rule in `RadialChainRule`
therefore decomposes the sum of second derivatives of the left side as
the fixed-height sum plus $\partial_t^2 u(t)(g)$. The factor $m(x)$ on
the right is independent of $s$. Evaluating both sums by `EllipticFlow`
gives $L u(t)(g)=S_{p(t)}(L\psi)(g)+\partial_t^2 u(t)(g)$, with the plus
sign coming from the minus sign on the squares in $L$.
