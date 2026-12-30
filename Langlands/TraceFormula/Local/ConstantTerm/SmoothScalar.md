# Smoothness of the normalization factor

The real smoothness assertion in [AuxiliaryTests](AuxiliaryTests.md)
uses the square root of a Haar modulus on the group downstairs. The proof
here only needs continuity of that modulus and its translation law.

## A scalar with multiplicative translates

Let `d` be a positive continuous real function on a finite-dimensional
real Lie group with a boundaryless model. Suppose
`d(mx)d(1) = d(m)d(x)`. Take a smooth compactly supported bump `b`
at the identity with values in `[0,1]` and `b(1) = 1`. The integral
`c = ∫ b(x)d(x) dx` against left Haar measure is finite by compact support.
The integrand is nonnegative and strictly positive on a neighborhood of
the identity, so `c > 0` by positivity of Haar measure on nonempty open sets.
Left invariance and the translation law give

`d(m)c = d(1) ∫ b(m⁻¹x)d(x) dx`.

When `m` lies in a compact neighborhood `K`, the integral may be restricted
to the compact product of `K` and the closed support of `b`. On that
product `d` is a fixed continuous weight. The kernel `(m,x) ↦ b(m⁻¹x)`
is smooth. Thus `contMDiff_boundarylessWeightedIntegral` gives smoothness
of the right side locally. Multiplication by `c⁻¹` proves
`smooth_positive_translate` for the complex-valued inclusion of `d`.

## Application to the radical

Consider a continuous orbit parameter `p` such that
`j(p(mz)) = ι(m)j(p(z))`. For fixed `m`, the automorphism of the radical
at `p(mz)` is the composite of the one at `p(z)` with conjugation by
`ι(m)`. To define this last automorphism on the radical, take the inverse
of the automorphism at `p(1)` followed by the one at `p(m)`. The twisted
adjoint translation identity checks this formula on each radical element.
Writing \(e_m\) for this automorphism of the radical, multiplicativity of
the Haar character gives
\[
 \delta_P(p(mz))=\delta_P(p(z))\,\mathrm{mulEquivHaarChar}(e_m).
\]
Take positive square roots and use the formula again at \(z=1\) to see
that \(d(z)=\sqrt{\delta_P(p(z))}\) satisfies the translation law above.
The orbit homeomorphism at \(p(1)\) transfers local compactness of the
Levi group to its twisted space. Hence `LeviChart.continuous_modulus`
gives continuity, and the scalar result proves `smooth_root_of_left`.
