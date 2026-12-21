# Uniform growth of restricted rational sums

`Adelic.KernelGrowthStatement` concerns a connected reductive group
$G$ of relative dimension $d$ over a number field $F$. Fix a closed
matrix embedding $\rho$ of positive size, an algebraic automorphism
$\theta$ and a test $f$ satisfying `IsAdelicTestFunction`.
For $A=G(\mathbb A_F)$, any subset $s$ of $A$ and $x\in A$, put
$$
\Phi_{s,x}(y)=\sum_{\gamma\in G(F)\cap s}
 f^1(x^{-1}\gamma\theta(y)).
$$
Here $f^1$ uses the full positive split central average. The auxiliary
character is taken out of the sum. At the parabolic diagonal it
contributes a single factor $\omega(x)$ of absolute value one.

The assertion requires continuity in $y$, smoothness of each infinite
slice in the manifold model of $G$ and a common open right level at
the finite places. For some integer $e\ge 0$, each word $w$ of
right-orbit derivatives admits a bound
$$
|D_w\Phi_{s,x}(y)|\le B_w H_\rho(x)^e
$$
uniformly in $s,x,y$. Here $H_\rho$ is `RepresentationGrowth.adelicHeight`
and $D_w$ is `adelicIteratedDirectionalValue`. The empty word gives
the bound on the function. Independence of $e$ from $w$ allows
arbitrarily many derivatives in a unipotent decay estimate.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 8617–8654 on the rational kernel, central integral and elementary
growth estimate, and 9610–9639 on restricting rational terms.
The uniform version here is a strengthening motivated by counting
differences of rational points. If two summands meet the support
modulo the centre, their quotient lies in a conjugate by $x$ of a
fixed compact set modulo the centre. It is rational, hence norm one.
The right argument cancels in this quotient. This explains the choice
of a bound in $x$ alone.
