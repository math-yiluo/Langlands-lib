# Convolutions of pulled-back adelic tensors

This module computes the convolution of two pulled-back adelic tensors on
the cyclic Weil group \(W = \mathrm{Res}_{L/K}\mathrm{GL}_n\). When the
first finite factor is the indicator of a compact open subgroup that fixes
the second finite factor on the left, the convolution is again a pulled-back
tensor. Its archimedean factor is a convolution of two archimedean kernels.
The module then shows that this archimedean factor is nonnegative, and
positive at a chosen point, for suitable kernels. Finally it gives the
convolution form of the three-factor nonvanishing theorem
`cyclicTensor_twistedOrbital_ne_zero`. The simple twisted trace formula
needs this form because its test function is a convolution \(f_1 * f_2\).

Throughout, \(\Phi\) is the adelic comparison
`cyclicWeilAdelicMap K L n` from the adelic points of \(W\) to
\(\mathrm{GL}_n(\mathbb{A}_L)\), and `cyclicWeilAdelicEquiv` is the same
map as a continuous multiplicative equivalence.

## The convolution formula

For a measure \(\mu_W\) on the adelic points of \(W\), a set \(K'\) of
finite adelic points and two smooth compactly supported archimedean
kernels \(\alpha, \alpha'\), `cyclicArchimedeanConvolution` is
\[
c(x) = \int \alpha(z)\,\alpha'(z^{-1}x)\,d\mu'(z), \qquad
x \in \mathrm{GL}_n(L_\infty).
\]
Here \(\mu'\) is the slice measure `finiteSliceMeasure` over \(K'\) of
the image of \(\mu_W\) under \(\Phi\). It is the image under the
archimedean projection of that measure restricted to the elements with
finite part in \(K'\).

`convolution_cyclicAdelicTensor_subgroupIndicator`: let \(K'\) be a
compact open subgroup of \(\mathrm{GL}_n(\mathbb{A}_{L,f})\) and let \(b\)
be a compact finite test with \(b(kx) = b(x)\) for \(k \in K'\). Then for
every \(g\),
\[
\int \bigl(\alpha \otimes 1_{K'}\bigr)(\Phi(y))\,
  \bigl(\alpha' \otimes b\bigr)(\Phi(y^{-1}g))\,d\mu_W(y)
  = c\bigl(\Phi(g)_\infty\bigr)\, b\bigl(\Phi(g)_f\bigr).
\]
The proof uses `Hecke.convolutionIntegral_comp_continuousMulEquiv` to move
the convolution to \(\mathrm{GL}_n(\mathbb{A}_L)\) with the image measure.
It then applies `CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator`,
which evaluates the convolution of two tensors there.

`cyclicConvolutionTest` is the convolution
\(g \mapsto \int f_1(y)\, f_2(y^{-1}g)\,d\mu_W(y)\) of two compactly
supported continuous functions, as a compactly supported continuous
function. Continuity and compact support come from
`Langlands.Analysis.continuous_convolution_compactlySupported` and
`Langlands.Analysis.hasCompactSupport_convolution_compactlySupported`.
`cyclicConvolutionTest_apply` gives its values.

## Positivity of the archimedean factor

`integral_re_of_isNonnegReal` states that if a complex function takes
nonnegative real values, the real part of its integral is the integral of
its real part. No integrability hypothesis is needed, since the function
is the complexification of its real part.

`cyclicArchimedeanConvolution_re_nonneg`: if both kernels take
nonnegative real values, \(c\) has nonnegative real part everywhere.

`cyclicArchimedeanConvolution_re_pos`: let \(\mu_W\) be a Haar measure
and \(K'\) a compact open subgroup. If both kernels take nonnegative real
values, \(\alpha(1) > 0\) and \(\alpha'(x_0) > 0\), then
\(\operatorname{Re} c(x_0) > 0\). The image of \(\mu_W\) under \(\Phi\)
is a Haar measure, so by `isHaarMeasure_finiteSliceMeasure` the slice
measure is a Haar measure on \(\mathrm{GL}_n(L_\infty)\). The integrand
\(z \mapsto \alpha(z)\alpha'(z^{-1}x_0)\) is continuous, compactly
supported, nonnegative, and positive at \(z = 1\). Mathlib's
`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero` then gives a
positive integral.

`cyclicArchimedeanConvolution_mem_of_ne_zero`: if \(c(x) \neq 0\), then
\(x\) lies in the pointwise product
\(\operatorname{tsupp}\alpha \cdot \operatorname{tsupp}\alpha'\) of
the topological supports of the kernels. Otherwise the integrand
\(\alpha(z)\alpha'(z^{-1}x)\) vanishes for every \(z\), since
\(x = z \cdot z^{-1}x\).

## Nonvanishing in convolution form

`exists_cyclicConvolution_twistedOrbital_ne_zero` takes the hypotheses of
`cyclicTensor_twistedOrbital_ne_zero` except those on the archimedean
factor and the two tests. These are three distinct finite places
\(p_0, p_1, p_2\) of \(K\), the norm-one point \(\delta\) with closed
twisted orbit and commutative twisted centralizer, the binary exterior
factors \(b_w\) and factors above \(p_2\), and the local nonvanishing at
\(p_0\) and \(p_1\). It also takes two kernels \(\alpha, \alpha'\)
with nonnegative real values, with \(\operatorname{Re}\alpha(1) > 0\)
and \(\operatorname{Re}\alpha'(x_0) > 0\) at the archimedean component
\(x_0\) of \(\Phi(\delta)\). Let \(b_F\) be the finite test with the
factors \(F\) above \(P = \{p_0, p_1, p_2\}\) and \(b_w\) elsewhere.
The theorem produces a compact open subgroup \(K'\). For the Haar
measure on the adelic points of \(W\), the convolution of the pullbacks
of \(\alpha \otimes 1_{K'}\) and \(\alpha' \otimes b_F\) is the
pullback of \(c \otimes b_F\). Its positive average has a nonzero
twisted orbital integral at \(\delta\) for every compatible quotient
measure.

The kernels are inputs, so that a caller can bound the support of \(c\)
by `cyclicArchimedeanConvolution_mem_of_ne_zero` before choosing the
finite factors.

In the proof, `CompactFiniteGLTest.exists_compactOpen_leftInvariant` gives
compact open subgroups fixing \(b_F\) and the corresponding baseline test
on the left. \(K'\) is their intersection, which is compact as a closed
subset of the first. The convolution formula expresses both convolutions
as pullbacks of \(c \otimes b_F\) and of \(c \otimes b_{F_0}\) with the
same \(c\), where \(F_0\) is the `cyclicBaselineFamily`. The positivity
lemmas supply the hypotheses on \(c\) for
`cyclicTensor_twistedOrbital_ne_zero`.
