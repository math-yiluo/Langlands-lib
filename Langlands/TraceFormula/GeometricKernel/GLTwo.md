# The Borel subtraction for split GL₂ over the rationals

`GeometricKernel.GLTwo` gives the ordinary specialization of the formulas
in Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See the strict dual cone at lines 2898–2903, Iwasawa extension at
5641–5656, central averaging at 8610–8623, and the parabolic kernel and
modified diagonal at 9443–9456 and 9513–9519.

Use $G=\mathrm{GL}_{2/\mathbb Q}$, the identity twist and the trivial
auxiliary character. Write $A=G(\mathbb A_{\mathbb Q})$ and
$\Gamma=G(\mathbb Q)$ in its principal image. `borel` is the rational
image of the standard parabolic with two singleton blocks. The block
comparison `GeneralLinearStandardFamily.mem_parabolicRationalSubgroup_blockIndex_iff`
identifies its rational cosets with those for the upper triangular Borel $B$.
The upper unitriangular $N$ uses the two-block subgroup functor for $1+1=2$.
The measure on $N(\mathbb Q)\backslash N(\mathbb A)$ is the intrinsic
`normalizedRationalQuotientHaarMeasure`. Its comparison with the matrix
quotient probability is given by
`GeneralLinearBlockUnipotent.map_quotientHomeomorph_normalizedRationalQuotientHaarMeasure`.

For a test $f$ on $A$, `average` is $f^1$ integrated against
`positiveCentreHaarMeasure`. The two kernel formulas are

$$
K_G(x,y)=\sum_{d\in\Gamma} f^1(x^{-1}dy),\qquad
K_B(x,y)=\int_{N(\mathbb Q)\backslash N(\mathbb A)}
 \sum_{d\in B(\mathbb Q)}f^1(x^{-1}dny)\,dn.
$$

For the standard compact, write $x=bk$ with $b$ upper triangular. The
simple root coordinate `rootHeight` is the difference of `iwasawaLog`
coordinates, $h(x)=\log|b_{11}|_{\mathbb A}-\log|b_{22}|_{\mathbb A}$.
The fundamental weight on the relative line is half the simple root.
Consequently the strict dual cone at $t=\alpha(T)$ uses $h(x)>t$.
The relative dimensions for $G,B$ are zero and one. With these signs
`diagonal` is

$$
K_G(x,x)-\sum_{r\in B(\mathbb Q)\backslash\Gamma}
 {\bf 1}_{h(rx)>t}\,K_B(rx,rx).
$$

`quotientDiagonal` evaluates this expression at a chosen representative
of the canonical split-centre quotient. These definitions make sense as
Lean expressions for arbitrary functions. Convergence of the sums and
integrals and independence of representatives require separate results.
