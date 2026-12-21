# Rapid decay after the signed sum over twisted upper parabolics

`Adelic.RelativeDecayStatement` uses `OrbitPairingStatement`,
`SiegelSupportStatement`, `KernelGrowthStatement` and
`RadicalDecayStatement` as hypotheses. It concerns the connected
reductive group and based action of `Adelic.diagonal`, with compact
factors whose compact subgroup is the one used for the height.

Write $H_\rho$ for `RepresentationGrowth.adelicHeight` of a closed
matrix embedding of positive degree. Fix an adelic test $f$, the
parameters $T_1,p$ and any natural number $m$. The required estimate is

$$
|L_{Q,s}(x,p)| H_\rho(x)^m\le B
\qquad (x\in S^Q(T_1,p)\cap G(\mathbb A)^1).
$$

Here $L$ is `relativeKernel` and $S^Q$ is `ArthurTruncation.truncatedSiegelSet`.
The absolute value encloses the entire signed sum over twisted upper
parabolics. $B$ is uniform over ordinary $Q$, characters with values in
the circle, and masks $s$ satisfying the following condition for every
twisted standard parabolic with underlying group $P$ and radical $N$.
Membership in $s$ of $d\in P(F)$ is unchanged by replacing $d$ by
$d\theta(u)$ for $u\in N(F)$. No regularity inequality on $p$ enters
this local estimate. The subsequent partition of the global sum imposes
such an inequality.

The point of the four inputs is to use the support bound on an active
term, pair all indices by the same large orbit and then use the gain for
one difference of kernels. The gain may be taken to arbitrary order
against a fixed loss in $H_\rho$. Growth at order zero also controls
the case of bounded simple heights on the norm-one Siegel set.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9592–9605, 9833–9862 and 9885–9921. This auxiliary estimate is
motivated by the alternating sum in Proposition 9.1.1 and the relative
partition in Theorem 9.1.2. It asks for direct pointwise decay of the
sum with both chamber factors, sufficient for summation using a matrix
height on the rational points.
