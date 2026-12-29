# Haar scaling for the normalized constant term

For a twisted Levi chart `P`, write \(T_{dg,dm}\) for
`P.constantTerm dg dm ω f`. The theorem `constantTermMes` proves
`ConstantTermMesStatement` of [Basic](Basic.md). For Haar measures on the
ambient group and the Levi subgroup and nonzero \(a,b\in\mathbb R_{\ge 0}\),
\[
  T_{a\,dg,b\,dm} = (a/b)\,T_{dg,dm}.
\]
This is the change of coordinates for the measure lines in the constant term.
In the expression \(T_{dg,dm}\otimes dm\), the factor \(b\) from the Levi
measure cancels the denominator. The remaining factor \(a\) agrees with the
change of \(f\otimes dg\).

## Proof

Evaluate both functions at \(y\) and unfold `LeviChart.constantTerm`.
The integrand \(\omega(k) f(k^{-1}j(y)uk)\) and the factor
\(\sqrt{\delta_P(y)}\) are independent of the two measures. By
`IwasawaChart.radicalMeasure_smul` in [IwasawaProof](IwasawaProof.md), the
measure on \(U\times K\) acquires the factor \(a/b\). Mathlib's
`MeasureTheory.integral_smul_nnreal_measure` pulls this factor outside the
Bochner integral. This identity needs no integrability hypothesis, so the
argument works for every character `ω : G →* ℂˣ` and function `f : X → ℂ`.
Finally `NNReal.smul_def` and `Complex.real_smul` express the scalar action as
complex multiplication. `mul_left_comm` moves the scalar past the square root.

## Normalization

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, §I.3.1, pp. 56–57, give the Iwasawa measure and the description using
`Mes` (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
As explained in [Basic](Basic.md), the normalized integrand and modulus follow
Waldspurger, *La formule des traces locale tordue*, §5.4, p. 125
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
