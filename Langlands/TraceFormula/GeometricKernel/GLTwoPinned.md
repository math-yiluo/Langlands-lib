# The two-variable comparison for the pinned twist of GL₂

`GLTwo.PinnedStatement` takes the central average, parabolic descent,
signed diagonal descent, `GLTwo.CutoffStatement` and `GLTwo.DescentStatement`
as hypotheses. It asserts that `GLTwo.pinned` is a pinned automorphism in
the sense of `Endoscopy.Truncation.IsPinned`, differs from the identity,
and sends each positive central scalar to its inverse. With the identity
twist and trivial character the two signed sums in `GLTwoTwist` agree
with the ordinary formulas of `GLTwo`, upstairs and on the quotient, for
every function and real cutoff parameter.

For either automorphism, let $\tau$ denote its adelic action. It fixes
the adelic upper unitriangular group pointwise and fixes $a(u)$ for all
$u$. For any compact $C$ there is a compact $D\supset C$ such that
`InSiegel C u x` implies `InSiegel D u (τ x)` for every $u,x$.

Let $\omega$ be a continuous circle-valued character trivial on the
rational group and the positive centre. For continuous compactly
supported $f$, the kernel comparison for $P=G,B$ reads

$$
 K_{\widetilde P}(x,y)=\omega(y)K_P(x,\tau(y)),
$$

where $K_P$ on the right uses the trivial character. For each real
cutoff parameter, the translated Borel series has the indicated sum for
any section of the rational cosets. The twisted diagonal is measurable,
bounded on compact sets and invariant on the left by the product of the
positive centre with the rational group. Its measurable quotient function
pulls back to the original diagonal.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4085–4100, 8468–8474, 8617–8623, 9443–9456 and 9513–9519.
The signed antidiagonal change of base point in `GLTwoTwist` gives
$g\mapsto\det(g)^{-1}g$ in dimension two. This fixes determinant-one
matrices and preserves upper triangularity. Consequently
$\tau(ny)=n\tau(y)$ in the radical average. Simultaneous rational
translation of the two arguments reduces to rational translations in
the ordinary kernel, with the second translation acted on by $\tau$.
