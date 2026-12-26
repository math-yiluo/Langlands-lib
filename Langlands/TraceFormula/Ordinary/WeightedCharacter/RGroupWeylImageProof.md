# Proof of the realization of stabilizer sums on normalized induction

`RGroup.weylImage` proves `RGroup.WeylImageStatement`. The proof combines the
smooth interpolation theorem `RGroup.weylIsolation` (proving
`RGroup.WeylIsolationStatement`) with the packet Fourier formula
`RGroup.weylPacket` (proving `RGroup.WeylPacketStatement`) and the operator form
`rationalSemistandardFourier_operator` of the semistandard Fourier family.

Fix the component $t$, the lifts of the Weyl classes, a representative $A$ of the
unitary orbit of $t$ and a vector $z$ in the product-induced coefficient space at
$A$. Write $S(z)$ for `stabilizerSum`.

**First conclusion.** By `weylIsolation` there is a smooth coherent section $v$
whose packet comparison sum `packetSection` at the orbit of $t$ takes the value
$S(z)$ at $A$. Applying `weylPacket` to $v$ at the orbit of $t$ itself gives

$$\widehat{f_0}(t,A) = c\cdot S(z),$$

where $f_0$ is the Schwartz packet `schwartzPacket` of $v$, $\widehat{\cdot}$ is
`rationalSemistandardFourierFamily`, and $c$ is the real constant
`sourceWeylScale` viewed in $\mathbb C$. This constant is the product of
the positive constant of `SourceConstants.gammaReal_pos` and the square of the
positive constant of `SourceConstants.cReal_pos`, so $c \neq 0$. The Fourier
family is linear in the Schwartz function, so $f = c^{-1} f_0$ satisfies
$\widehat f(t,A) = S(z)$.

**Second conclusion.** Let $d(A)$ be the formal degree
(`representationFormalDegree`) of the inducing discrete series representation $A$
for the Haar measure `mu` on the quotient of the Levi subgroup of $t$ by its split
central component, and set $g(x) = d(A)\, f(x^{-1})$, that is,
$g = d(A)\cdot$ `Space.check` $f$. Substituting the first conclusion, the
endomorphism of $E$ attached by `coefficientTensorToEnd` to $e(S(z))$ is that
attached to $e(\widehat f(t,A))$. The theorem
`rationalSemistandardFourier_operator` identifies the latter with $d(A)$ times the
Schwartz action of the inverted function `Space.check` $f$ on the normalized
induction $E$. Linearity of `schwartzAction` in the Schwartz function then shows
that the Schwartz action of $g$ is this endomorphism.
