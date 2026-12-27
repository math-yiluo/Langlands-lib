# Opposite factors on a line modulo ambient twists

Let $f:H\to G$ be a morphism of affine locally finite type group schemes
over a nonarchimedean local field. Write $Z$ for the inclusion of unitary
unramified characters of $H$ in the complex unramified characters.
Take a `FixedNormalization` for the two families $J,J'$ with regular
functions $q,m,d$ as in `SquareUnitary`. Put
$\sigma(y)=m(Zy)/d(Zy)$ on the unitary torus.

`RankOneFactorsStatement` assumes a complex curve $\tau$ of unramified
characters of $H$ with entire character evaluations. Its imaginary axis
is $Z\rho(a)=\tau(ia)$ for a unitary curve $\rho$. The rank-one condition
used here is that every unitary character of $H$ has the form
$y=(f^*x)\rho(a)$ for some unitary unramified character $x$ of $G$ and
$a\in\mathbb R$. This condition is an explicit hypothesis.

There are meromorphic opposite factors $r,s$ along the imaginary axis in
the sense of `IsOppositePair`. Near every imaginary parameter,
$$
 q(\tau(z))^2\,m(\tau(z))/d(\tau(z))=(r(z)s(z))^{-1}.
$$
For **every** expression $y=(f^*x)\rho(a)$ the same product identity
holds with left side $q(Zy)^2\sigma(y)$ and right side evaluated at
$ia$. Both factors are analytic and nonzero at $ia$ exactly when
$q(Zy)\ne0$. At every $a$, including zeros of the pole product,
$$
 \operatorname{axisRatio}(r,s)(ia)=
 \sigma(y)/\operatorname{polarScale}(\sigma(y))^2.
$$
Here `axisRatio` fills the removable singularities of $r/s$. In
particular the value depends only on $y$. For each balanced realization
with these cleared operators, the isometry $U(y)$ equals $r(ia)^{-1}J(Zy)$
wherever $J$ is defined. Its inverse equals $s(ia)^{-1}J'(Zy)$ wherever
$J'$ is defined. The scalar product identity uses Lean's convention
$0^{-1}=0$, including at zeros of $q$.

## Origin

This is a derived link between the opposite factors in Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), §2, especially (2.4) and Lemma 2.1, and the common pole clearing
in `StandardUnitary`. The reflected fourth root of `PolarFactors` can
be chosen to equal the positive `polarScale` on the axis. Its use
identifies the quotient entering Arthur's half shift with the phase of
the same normalization that gives the isometries. The statement treats
one line and makes no assertion of compatibility between different
rank-one pairs.
