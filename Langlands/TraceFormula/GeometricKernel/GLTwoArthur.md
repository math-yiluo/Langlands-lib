# The full Borel radical integral on split GL₂

For $G=\mathrm{GL}_2/\mathbb Q$, take $B$ upper triangular with upper
unitriangular radical $N$. Write $m(a)=\operatorname{diag}(a_0,a_1)$ for
$a\in(\mathbb Q^\times)^2$, mapped to the adelic points by the principal
embedding. Let $f$ be continuous and compactly supported and let $f^1$
be `GLTwo.average`, the average along the full positive split centre.
`GLTwo.ArthurStatement` compares `borelKernel`, defined using the
probability on $N(\mathbb Q)\backslash N(\mathbb A)$, with

$$
K(x,y)=\sum_a\int_{N(\mathbb A)} f^1(x^{-1}m(a)ny)\,dn.
$$

Here `normalizedHaarMeasure` gives the rational lattice covolume one.
The assertion includes pointwise summability over $a$, integrability for
each $a$, summability of the integrals of absolute values, integrability
of the sum and equality with `borelKernel` in both orders. The comparison
uses the rational factorization of an upper triangular invertible matrix
as a diagonal times an upper unitriangular matrix. This puts the rational
unipotent variable next to the integration variable in the quotient kernel.

For $t=\alpha(T)$ and $y=\delta x$ the ordinary formula required is

$$
k^t(x)=K_G(x,x)-\sum_{\delta\in B(\mathbb Q)\backslash G(\mathbb Q)}
  \mathbf 1_{\mathrm{rootHeight}(y)>t}K(y,y).
$$

The strict cutoff uses the difference of the two Iwasawa logarithms.
Both arguments undergo the same rational translation. For the identity
or signed pinned inverse transpose and a continuous circle character
trivial on the principal subgroup and the positive split centre, the
statement replaces the first term by `twistedGroupKernel` and $K(y,y)$
by $\omega(y)K(y,\theta(y))$. The twist fixes $N$ pointwise in this
rank. The coset sums here use chosen representatives. Representative
independence and the integrability application are treated in
`GLTwoPinned` and `GLTwoApplication`.

## Origin and scope

* Arthur, `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
  `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`,
  pp. 924 and 938 (PDF pp. 14 and 28), gives the full radical kernel
  and modified diagonal. For the ordinary comparison take $\omega=1$
  and restrict to norm-one arguments with the test $f^1$ there. The
  formula above spells out the two standard parabolics and their signs.
* Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`,
  folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
  `1204.2888.tex`, SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
  lines 8617–8623, 9443–9456 and 9513–9519, supplies the central average,
  rational quotient integral and signed diagonal.
* Müller–Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256
  `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`,
  §12, PDF p. 17, uses the sum inside the full radical integral. For the
  common smooth tests on the norm-one group, the pinned version at
  $\omega=1$ has that order on replacing $y$ by $\theta(y)$ in the
  integral of the sum.
