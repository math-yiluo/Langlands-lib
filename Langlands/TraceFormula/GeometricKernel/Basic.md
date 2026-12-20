# The parabolic kernel and the geometric diagonal

Use the chart $g\mapsto g\delta_0$ of a rational twisted space with
$\theta=\mathrm{Ad}(\delta_0)$ preserving the standard pair. Write $A$ for
$G(\mathbb A)$, $\Gamma$ for the rational image, $Z$ for the full positive
split centre $\mathfrak A_G$, and $P,M$ in the Lean parameters for the
images of the rational parabolic and Levi. The parameter $N$ is the adelic
unipotent radical and $\Lambda\subset N$ its rational lattice. The action
on the right of the chart is $g\cdot y=g\theta(y)$.

The `centralAverage` of a test in these coordinates is
$f^1(g)=\int_Z f(zg)\,dz$. This uses all of $Z$, even in the twisted case.
For $s\subseteq A$, `rationalSum` sums over $p\in P$ with $p\in s$.
The choices of interest are the whole set and a single class of elements
with conjugate quasi-semisimple parts, in rational coordinates.
`quotientSum` evaluates this sum at a representative of $q=\Lambda n$.
With the probability measure on $\Lambda\backslash N$, `parabolicKernel` is

$$
K_{\widetilde P,s}(x,y)=\int_{\Lambda\backslash N}
 \sum_{p\in P\cap s}\omega(y) f^1(x^{-1}p\theta(n y))\,dq.
$$

The source uses a continuous unitary character trivial on $Z\Gamma$.
`ordinaryKernel` sets $\theta=1$, $\omega=1$ and takes all elements.
`leviKernel` integrates `leviSum` for the full sum, in the order

$$
\int_N\sum_{m\in M}\omega(y) f^1(x^{-1}n^{-1}m\theta(y))\,dn,
$$

with $dn$ normalized by the same rational covolume. The twist acts on
$y$ alone here because the radical is on the left of $m\delta_0$.

`modifiedDiagonal` uses a finite index of standard twisted parabolics,
the relative dimensions $d_i=\dim\mathfrak a_{\widetilde P_i}^{\widetilde G}$,
the dual cone functions $c_i(x)=\widehat\tau_{\widetilde P_i}(H_0(x)-T)$
with the appropriate projection, and the kernels above. It is

$$
\sum_i(-1)^{d_i}\sum_{\xi\in P_i\backslash\Gamma}
 c_i(\xi x)K_i(\xi x,\xi x).
$$

The inner sum is `parabolicDiagonal`. In split rank one modulo the centre,
with the whole group and the Borel of split $\mathrm{GL}_2$, the dimensions
are $0,1$. Thus the expected formula subtracts the Borel sum from the full
diagonal. In particular this operation differs in its definition from
`Langlands.Endoscopy.Truncation.truncatedDiagonal`, which truncates a kernel
column in its first argument before evaluating on the diagonal.

These are expressions on groups with the data explicit. They use Lean's
total sums, integrals and chosen representatives. Invariance, convergence,
the identification of the two integrals, and realization of the indices and
measures for reductive groups are separate mathematical assertions.

Source. Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`,
SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See chapter 6 on the character and the kernel, §8.1 for $f^1$, §8.2 before
the fundamental identity, §9.1 before Proposition 9.1.1, and the opening
of §10.1 for the Levi integral. Chapter 10 assumes two-sided $K$-finiteness.
Only its expression for the integral is used here. The erratum on p. 128
concerns the auxiliary $j$ of §9.2, which does not enter these definitions.
