# The two norm cosets in the Gauss integral

`Langlands.Theta.quadraticGauss` proves `QuadraticGaussStatement`. This is a
step toward the character formula of AGIKMS, *Local intertwining relations and
co-tempered A-packets*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, p. 190. The argument expands the measure comparison in
`Langlands.Theta.Unitary.Internal.Cancel.gauss_cancel` to retain the difference
of the two coset integrals.

Write $E=F(\sqrt a)$, $N=N_{E/F}$ and choose additive Haar measure $\nu$ on
$E$. For $u\in F^\times$ set $n_u=|u|(uN)_*\nu$, where $|u|$ denotes the Haar
scaling factor. These measures are finite on compact sets since preimages
of balls centered at zero are compact. They give zero mass to the origin.
Multiplication in $E$ gives $n_{uN(w)}=n_u$ for every $w\in E^\times$.
Choose $t$ with $(a,t)_F=-1$. The norm subgroup has index two, so multiplying
by $v\in F^\times$ pushes $n_1+n_t$ to $|v|^{-1}(n_1+n_t)$, interchanging
the two summands if $v$ is a non-norm. By uniqueness of such homogeneous
measures, $n_1+n_t=R\mu$ for some $R\geq 0$.

The hypothesis on $g$ and the norm interpretation of the Hilbert symbol imply
$g=\psi$ almost everywhere for $n_1$ and $g=-\psi$ almost everywhere for $n_t$.
On every sufficiently large ball $B$ the integral of $\psi$ against $\mu$
vanishes. Consequently
$$
 R\int_B g\,d\mu = 2\int_B \psi\,dn_1
 = 2\int_{N^{-1}(B)}\psi(Nz)\,d\nu(z).
$$

The norm form defines a character of second degree. Choose a compact open
subgroup on which it is trivial and enlarge the threshold ball to contain the
norm image of its annihilator. Then $N^{-1}(B)$ is a compact open subgroup
containing this annihilator. The theorem `setIntegral_eq_weilIndex` evaluates
the last integral as a fixed positive multiple of the Weil index of the norm
form. In particular $R$ cannot vanish. Finally the coordinates of the
quadratic algebra exhibit the form as $x^2-ay^2$. The diagonal product formula
and inversion under negation give $\gamma(\psi)/\gamma(a\psi)$, which fixes
the phase including its sign.
