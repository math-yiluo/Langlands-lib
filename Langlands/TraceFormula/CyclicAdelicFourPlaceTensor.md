# Pulled-back adelic tests with factors prescribed over four lower places

This module extends the three-place lemmas of `CyclicFinitePlaceSelection`,
`CyclicRationalTestSelection`, `CyclicAdelicTestTensor`, `CyclicAdelicOrbitalTensor` and
`CyclicAdelicConvolution` to four distinct finite places \(p_0, p_1, p_2, p_3\) of \(K\). The
local twisted orbital integrals are prescribed at three places (\(p_0, p_1, p_2\)), and the
fourth place \(p_3\) carries a characteristic-type factor, as in the isolation step of a
global twisted trace argument. Throughout, \(L/K\) is a finite extension of number fields,
\(W = \operatorname{Res}_{L/K} \mathrm{GL}_n\) is the cyclic Weil group (`cyclicWeilGroup`),
and \(\Phi\) is its adelic comparison map `cyclicWeilAdelicMap` into \(\mathrm{GL}_n(\mathbb A_L)\).

## Rational points meeting four open sets

`exists_rationalGL_mem_four_finite_places`. For distinct finite places \(v_0, v_1, v_2, v_3\)
of \(K\) and nonempty open sets \(U_j \subseteq \mathrm{GL}_n(K_{v_j} \otimes_K L)\), there is
\(\delta \in \mathrm{GL}_n(L)\) whose image in each \(\mathrm{GL}_n(K_{v_j} \otimes_K L)\)
(`upperRationalLocalGL`) lies in \(U_j\). The proof extends the four sets by the whole group
at the other places of \(S = \{v_0, v_1, v_2, v_3\}\) and applies the density of
\(\mathrm{GL}_n(L)\) in \(\prod_{v \in S} \mathrm{GL}_n(K_v \otimes_K L)\)
(`localTensorRationalDensity`, weak approximation).

`exists_cyclicRationalNormOnePoint_mem_four_finite_places` is the same statement for the
local points \(W(K_{p_j})\): for nonempty open \(U_j \subseteq W(K_{p_j})\) there is
\(t \in \mathrm{GL}_{r+1}(L)\) whose rational norm-one point `cyclicRationalNormOnePoint`
has its \(p_j\)-component in \(U_j\) for \(j = 0, 1, 2, 3\). The sets are carried to
\(\mathrm{GL}_{r+1}(K_{p_j} \otimes_K L)\) by the homeomorphisms `localPointsHomeomorph`, and
`localPointsEquiv_cyclicRationalNormOnePoint` identifies the components of the rational point
with the images of \(t\).

## Four-place factorization

`archimedeanFiniteTensor_eq_fourPlaceTensor`. Let \(P = \{p_0, p_1, p_2, p_3\}\) and let \(S\)
be a finite set of places of \(L\) containing every place above \(P\). For upper factors
\(F_p\) over the places of \(P\), exterior factors \(b\) at all finite places of \(L\) and an
archimedean factor \(c\), the pulled-back tensor
\(g \mapsto c(\Phi(g)_\infty)\, b_F(\Phi(g)_f)\) of the extended family equals
\[
  s_{p_0}(g_{p_0})\, s_{p_1}(g_{p_1})\, s_{p_2}(g_{p_2})\, s_{p_3}(g_{p_3})\,
  \mathrm{ext}(\Phi(g)),
\]
where \(s_p\) is the grouped lower factor `cyclicLowerTestFactor` of \(F_p\) and
\(\mathrm{ext}\) is `cyclicTestExterior`. The proof is
`archimedeanFiniteTensor_extendUpperTests` followed by the expansion of the product over \(P\)
and `cyclicLowerTestFactor_atPlace` (which uses `GeneralLinearWeilAdelicLocalizationStatement`).

## Nonzero twisted orbital integral with three prescribed factors

`cyclicTensor_twistedOrbital_ne_zero_of_four`. Fix central data \(T \to W\) and an
automorphism \(a\) of \(W\) fixing it. Let \(\delta\) be a norm-one point with closed twisted
orbit and commutative twisted centralizer, with \(\Phi(\delta)\) integral outside \(S\). Assume:

- the archimedean factor \(c\) has nonnegative real part, positive at
  \(\Phi(\delta)_\infty\);
- the exterior factors \(b_w\) and the factors \(F_{p_3}\) take only the values \(0\) and
  \(1\), and equal \(1\) at the components of \(\Phi(\delta)\);
- the grouped lower factors at \(p_0\), \(p_1\) and \(p_2\) have nonzero local twisted orbital
  integrals at the corresponding components of \(\delta\)
  (`LocalTwistedOrbitalNonvanishingAt`);
- \(f\) and \(f_0\) are continuous compactly supported functions on \(W(\mathbb A_K)\) given by
  \(c\) and the finite tests of \(F\) and of its baseline family \(F_0\)
  (`cyclicBaselineFamily` at \(p_3\): the factors \(F_{p_3}\) over \(p_3\), and \(b\) over
  every other place).

Then, for every quotient measure compatible with Haar measure on the norm-one subgroup and a
right-invariant measure on the twisted centralizer that is finite on compacts and positive on
nonempty open sets, the twisted orbital integral at \(\delta\) of the positive average of \(f\)
is nonzero.

Proof. The baseline test \(f_0\) has nonnegative real part
(`archimedeanFiniteTensor_extendUpperTests_re_nonneg`) and positive real part at \(\delta\)
(`archimedeanFiniteTensor_extendUpperTests`, `cyclicTestExterior_eq_archimedean`), so its
orbital integral is nonzero (`normOneTwistedOrbital_ne_zero_of_re_nonneg`). By the four-place
factorization both \(f\) and \(f_0\) are the product of their lower factors at \(p_0, p_1, p_2\)
with the common function \(z \mapsto s_{p_3}(z_{p_3})\,\mathrm{ext}(\Phi(z))\), which is
invariant under insertion of local points at \(p_0\), \(p_1\) and \(p_2\)
(`cyclicTestExterior_mul_finitePlacePointInclusion`,
`atPlace_mul_finitePlacePointInclusion_of_ne`). `normOneTwistedOrbital_ne_zero_of_replaceFactor`
replaces the baseline factor at \(p_2\) by the prescribed one, and
`normOneTwistedOrbital_ne_zero_of_replaceTwoFactors` then replaces the factors at \(p_0\) and
\(p_1\).

## Convolution form

`exists_cyclicConvolution_twistedOrbital_ne_zero_of_four`. Under the same hypotheses, with the
archimedean factor replaced by two smooth compactly supported kernels \(\alpha, \alpha'\) on
\(\mathrm{GL}_n(L_\infty)\) with nonnegative real values, \(\alpha(1) > 0\) and
\(\alpha'(\Phi(\delta)_\infty) > 0\), there is a compact open subgroup \(K'\) of
\(\mathrm{GL}_n(\mathbb A_{L,f})\) such that the convolution (`cyclicConvolutionTest`, for Haar
measure on \(W(\mathbb A_K)\)) of the pullbacks of \(\alpha \otimes 1_{K'}\) and
\(\alpha' \otimes b_F\) is the pullback of \(c \otimes b_F\) for the archimedean convolution
\(c\) (`cyclicArchimedeanConvolution`), and its positive average has nonzero twisted orbital
integral at \(\delta\) for every compatible quotient measure. The subgroup \(K'\) is the
intersection of compact open subgroups leaving the finite tests of \(F\) and of \(F_0\)
left invariant (`CompactFiniteGLTest.exists_compactOpen_leftInvariant`);
`convolution_cyclicAdelicTensor_subgroupIndicator` gives the convolution formula, and
`cyclicArchimedeanConvolution_re_nonneg`, `cyclicArchimedeanConvolution_re_pos` give the
hypotheses on \(c\) for `cyclicTensor_twistedOrbital_ne_zero_of_four`.

## Origin

These are four-place forms of the global nonvanishing step for twisted orbital integrals.
The methods are those of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter 1: finite approximation of a rational point and the test
function with prescribed components at finitely many places and an isolating component at one
split place, in Lemma 2.5 and the proof of Proposition 2.7 (printed pp. 13–17). The four-place
arrangement is an adaptation of the globalization in Henniart–Lemaire, *Changement de base et
induction automorphe pour \(\mathrm{GL}_n\) en caractéristique non nulle*, Mém. SMF 124 (2011),
II.6.16 (printed pp. 131–132). Henniart–Lemaire II.6.16 fixes the tests at \(v_0\) and \(v_1\),
chooses \(\delta\) by approximation, and then chooses and shrinks the auxiliary test at \(v_2\)
to isolate its twisted orbit. The lemmas here take the factors at \(p_0, p_1, p_2\) and their
open sets of nonvanishing as inputs before \(\delta\) is chosen, and use a fourth place \(p_3\)
for isolation. The arguments are those of the three-place lemmas named above, with one more
factor carried along.
