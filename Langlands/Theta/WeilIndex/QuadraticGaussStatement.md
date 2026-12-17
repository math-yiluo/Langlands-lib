# The phase of the quadratic Gauss integral

Let $F$ be a nonarchimedean local field of characteristic zero, $\mu$ any
additive Haar measure and $\psi$ a nontrivial unitary additive character.
For $a\in F^\times$ nonsquare let $g$ be measurable with
$g(x)=(a,x)_F\psi(x)$ for $x\ne 0$. Then `Langlands.Theta.QuadraticGaussStatement`
asserts that there is a positive real $r$ such that on all sufficiently large
closed valuation balls $B$ centered at zero,
$$
 \int_B g(x)\,d\mu(x) = r\,\frac{\gamma(\psi)}{\gamma(a\psi)}.
$$
Here $\gamma(b\psi)$ is the index of $x\mapsto\psi(bx^2)$. The threshold ball
and $r$ may depend on the data. The value at zero is immaterial.

This is an intermediate calculation for the quadratic epsilon formula in
AGIKMS, *Local intertwining relations and co-tempered A-packets*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
p. 190. Its origin is the norm form $x^2-ay^2$ of the quadratic extension.
The two cosets of the norm subgroup contribute opposite signs under the
Hilbert symbol. Comparing their measures with the pushforward under the norm
relates the integral to the Weil index of this form. Identifying the phase
with the central Tate factor requires the conductor and Haar normalizations
of the latter. For a square parameter the character is trivial and the large
ball integral vanishes, so that case needs a different evaluation.
