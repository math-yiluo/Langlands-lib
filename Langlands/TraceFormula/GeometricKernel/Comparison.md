# The two orders of the Levi sum and radical integral

`Langlands.TraceFormula.GeometricKernel.Adelic.ComparisonStatement` uses a
connected reductive group over a number field, a maximal split torus,
a generic cocharacter and an automorphism $\theta$ preserving the resulting
minimal parabolic and Levi. Use its based action to index the standard
twisted parabolics. In the chart $g\delta_0$ put $\tau=\operatorname{Ad}(\delta_0)$
on adelic points. For continuous compactly supported $f$ write $f^1$ for
`Adelic.average hG f`. For any circle character $\omega$, put
$$R_m(n)=\omega(y) f^1(x^{-1}m\tau(ny)).$$
No continuity of the character is needed for fixed $y$.

For each such parabolic with Levi $M$ and radical $N$, the kernel
`Adelic.kernel` at `Set.univ` uses the rational parabolic sum and the
probability measure on $N(F)\backslash N(\mathbb A)$. The assertion is
$$
 K_{\widetilde P}(x,y)
 =\sum_{m\in M(F)}\int_{N(\mathbb A)}R_m(n)\,dn
 =\int_{N(\mathbb A)}\sum_{m\in M(F)}R_m(n)\,dn
 =\operatorname{unfolded}(x,y).
$$
The last expression places $n^{-1}$ to the **left** of $m$ and uses
$\tau(y)$. The full Haar measure gives the rational lattice covolume one.
The assertion includes pointwise summability, integrability of the terms
and the sum, and $\sum_m\int |R_m(n)|\,dn<\infty$.

The canonical homeomorphism from the rational quotient of $G(\mathbb A)^1$
to the positive split centre quotient preserves the specified measures.
The restriction of $f^1$ to $G(\mathbb A)^1$ is continuous with compact
support. For norm-one arguments all the arguments of $f^1$ in $R_m$
are norm-one. Thus this comparison uses only the restriction there.

## Source conventions

* Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`,
  folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
  `1204.2888.tex`, SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
  lines 8617–8623, 9443–9456, 9513–9519 and 10264–10271, gives the
  central convention, the quotient integral and the left radical formula.
* Arthur, `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
  `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`,
  pp. 924 and 938 (PDF pp. 14 and 28), takes $F=\mathbb Q$, $\theta=1$
  and $\omega=1$. The right radical formula then reads
  $\sum_m\int f^1(x^{-1}mny)\,dn$. The geometric diagonal translates
  **both** arguments by the same rational coset representative.
* Müller–Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256
  `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`,
  §12, PDF p. 17, takes $\omega=1$ and puts the sum inside the integral.
  Writing the rational twisted Levi element as $m\delta_0$ gives exactly
  $x^{-1}m\tau(ny)$ in left coordinates. The comparison is for norm-one
  tests obtained by restriction of the central average, in particular in
  the common smooth test space.

## Derivation

The rational Levi factorization and normalized quotient unfolding give
`unfolded`. For fixed $m$, the automorphism $n\mapsto m\tau(n)m^{-1}$
preserves the rational lattice, so it preserves normalized Haar measure.
Composition with inversion still preserves it by unimodularity. Substitution
into the left radical formula gives $R_m$. The uniform support bound in
`RadicalUnfoldingStatement` leaves finitely many $m$ even before integrating.
The norm-one support assertion uses projection of a compact set along the
positive central factor of `intrinsicNormOneDecomposition`. Substitution in
`Adelic.diagonal` uses the orbit dual-cone cutoff at the translated point.
The operation in `Langlands.Endoscopy.Truncation.KernelComparison` instead
truncates the first variable of a kernel column before diagonal evaluation.
