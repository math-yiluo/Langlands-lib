# The split integral on an intermediate parabolic

`LeviCoordinates.splitProfile` evaluates an adelic function at
$a(x)m k$, where $x$ is a vector of split coroot coordinates, $m$ is in
the intrinsic norm-one Levi and $k$ is in the Iwasawa compact. The split
point and the image of $m$ use the maps of the same standard parabolic
family. This is the coordinate change used for the intermediate kernel in
the conjugation argument of Labesse–Waldspurger, *La formule des traces
tordue*, `1204.2888.tex`, lines 11493–11515. The statement here retains the
split integral, including the density, before any identification with a
trace distribution on the Levi.

## Translation of the integrand

Write $D_J$ for `Adelic.relativeDiagonal` and $F_J$ for
`Adelic.relativeIntegrand`, the product of $D_J$ with the shifted Gamma
function. The setting is that of `Adelic.kernel_radical_mul` with rational
radical stability of the selection for every standard orbit index. Let
$n\in N_J(\mathbb A_F)$. In `relativePiece_radical_mul`, the piece indexed
by $I$ vanishes if $I\not\subseteq J$ by the triangularity of the signed
dual matrix. Otherwise, for each rational representative $a\in P_J(F)$,
$a n a^{-1}$ belongs to $N_J(\mathbb A_F)\subseteq N_I(\mathbb A_F)$ by
`kernelStructure` and `Idempotence.unipotentRange_le`. Left translation
by this element preserves the minimal height. The kernel gains the factor
$\omega(a n a^{-1})=\omega(n)$. This gives

\[
 D_J(nx)=\omega(n)D_J(x),\qquad F_J(nx)=\omega(n)F_J(x)
\]

by summation and `shiftGamma_radical_mul`, since both heights in the
displacement are unchanged. These identities require no assertion of
integrability on a parabolic quotient.

## Measure and hypotheses

`Adelic.relativeIntegrand_split` assumes in addition that the selection is
stable under rational twisted conjugacy, the character is trivial on the
adelic radical of $J$, and $F_J$ is integrable on $P_J(F)\backslash
G(\mathbb A_F)^1$. It proves almost everywhere integrability of the split
profile in $(m,k)$ and the identity

\[
 \int_{P_J(F)\backslash G(\mathbb A_F)^1} F_J
 = c\int \delta_J(a(x))^{-1}
     \left(\int F_J(a(x) m k)\,d(m,k)\right) dx .
\]

Here $d(m,k)$ is `leviCompactMeasure`, using a rational fundamental domain
in the norm-one Levi and compact Haar probability. The outer density is
`relativeSplitCoordinateDensity`. The positive constant $c$ can be fixed
for the parabolic before choosing the test, character, selection, truncation
parameter and translation. The proof applies
`StandardParabolicFamily.exists_integral_parabolicQuotient_eq_split` via
`LeviCoordinates.exists_splitComparison`. The two quotient subgroups agree
by `parabolicNormOne_eq`. Measurability and rational invariance come from
`measurable_relativeIntegrand` and `relativeIntegrand_mul`, while the radical
identification uses `Standard.unipotentToParabolic_comp`.
