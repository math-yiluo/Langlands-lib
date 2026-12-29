# The normalized constant term on Schwartz–Bruhat spaces

`Langlands.TraceFormula.Local.ConstantTerm.constantTermSchwartz` proves
[`ConstantTermSchwartzStatement`](Parabolic.md). Let `P` be a twisted Levi
chart with Hausdorff twisted spaces $X,Y$ and locally constant modulus. Fix
Haar measures $dg,dm$ on the two groups and a character $\omega$ whose
complex values depend continuously on the group element. There is a unique
complex-linear map $T$ from `SchwartzBruhat X` to `SchwartzBruhat Y` with

$$
 (Tf)(y)=\delta_P(y)^{1/2}\int_{U\times K}
 \omega(k) f(k^{-1}j(y)u k)\,d\nu(u,k),
 \qquad \nu=\texttt{P.radicalMeasure dg dm}.
$$

This is the test-function map of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
with the normalization of Waldspurger, *La formule des traces locale
tordue*, §5.4, p. 125 (`waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
As explained in [Basic](Basic.md), the display on p. 56 uses conjugation
by $uk$ and the inverse character. The formula above follows p. 125,
including the square root of the modulus, right multiplication by $u$
and the weight $\omega(k)$.

## Proof

Unfolding [`IwasawaChart.radicalMeasure`](Iwasawa.md) gives two cases.
If a product of Haar measures satisfies the Iwasawa formula, the definition
chooses such a measure. The first part of its specification gives Haar
measures $du$ and $dk$ with $\nu=du\otimes dk$. Apply
[`SimultaneousTransfer.parabolicTest`](../../../Endoscopy/SimultaneousTransfer/ParabolicTest.md)
to `P.parabolicChart h du dk`, where `h` is local constancy of the modulus.
This gives a complex-linear map into the Schwartz–Bruhat space of $Y$.
After substituting the product for $\nu$ in `LeviChart.constantTerm`, its
evaluation formula agrees by definition with `ParabolicChart.constant`.
The chart uses the same embedding and actions and sets `root y` equal to
`NNReal.sqrt (P.modulus y)`.

If no product satisfies the formula, `radicalMeasure` is zero by definition.
Then `integral_zero_measure` gives the required evaluation law for the zero
linear map. The argument thus needs no assertion about existence or uniqueness
of the Iwasawa measure and proves neither of those assertions.

In both cases any two maps with the evaluation law agree at every input
$f$ and every point $y$. Extensionality of linear maps and of the underlying
functions gives their equality.
