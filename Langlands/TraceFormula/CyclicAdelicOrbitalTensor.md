# Nonzero twisted orbital integrals of adelic tests with prescribed lower factors

This module proves that a pulled-back adelic tensor has a nonzero global
twisted orbital integral at a chosen norm-one point. Two of its lower
finite-place factors are prescribed, and their local twisted orbital
integrals are assumed nonzero.

## Positivity at a closed orbit

`normOneTwistedOrbital_ne_zero_of_re_nonneg` works on the norm-one
subgroup of the adelic points of an affine group scheme over a number
field \(K\). Let \(f\) be a continuous compactly supported function whose
real part is nonnegative everywhere and positive at a norm-one point
\(\delta\). Assume the twisted orbit of \(\delta\) is closed. Then the
twisted orbital integral of the positive average of \(f\) at \(\delta\) is
nonzero for every quotient measure compatible with Haar measure on the
norm-one subgroup and a right-invariant measure on the twisted
centralizer.

The proof applies `twistedOrbitFunction_integrable_of_isClosed`, which
gives integrability from closedness of the orbit, and then
`twistedOrbitalIntegral_ne_zero_of_re_nonneg`. Nonnegativity and
positivity of the average at \(\delta\) come from
`normOnePositiveAverage_re_nonneg` and `normOnePositiveAverage_re_pos`.

## Binary factors

The binary lemmas show that values in \(\{0,1\}\) are closed under finite
products and binary products, and that multiplying a complex number with
nonnegative real part by such a value keeps the real part nonnegative.
`awayCharacteristic_eq_zero_or_eq_one` shows that the characteristic
function of the integral subgroup outside a finite set of places takes
only the values \(0\) and \(1\).

`archimedeanFiniteTensor_extendUpperTests_re_nonneg` combines them. If
the archimedean factor \(c\) has nonnegative real part and every finite
local factor of the extended upper family takes only the values \(0\)
and \(1\), the function \(g \mapsto c(g_\infty)\,b(g_f)\) built from the
extended family has nonnegative real part everywhere.

`cyclicBaselineFamily` keeps the prescribed upper factors over one lower
place \(p_2\) and uses the exterior factors \(b_w\) over every other lower
place.

## Three prescribed lower factors

For a finite extension \(L/K\) of number fields, the theorem
`cyclicTensor_twistedOrbital_ne_zero` concerns the cyclic Weil group
and its adelic comparison \(\Phi\). Let \(p_0, p_1, p_2\) be three distinct
finite places of \(K\), with set \(P = \{p_0, p_1, p_2\}\), and let \(S\)
contain every place of \(L\) above \(P\). Assume the following:

- the norm-one point \(\delta\) has a closed twisted orbit and a
  commutative twisted centralizer;
- the twisted automorphism fixes the central torus;
- \(\Phi(\delta)\) is integral outside \(S\);
- the archimedean factor \(c\) has nonnegative real part, and its real
  part is positive at the archimedean component of \(\Phi(\delta)\);
- the exterior factors \(b_w\) and the factors above \(p_2\) take only the
  values \(0\) and \(1\), and equal \(1\) at the components of
  \(\Phi(\delta)\);
- the grouped lower factors at \(p_0\) and \(p_1\) have nonzero local
  twisted orbital integrals at the corresponding components of
  \(\delta\);
- \(f\) and \(f_0\) are continuous compactly supported functions on the
  adelic Weil group with \(f(g) = c(\Phi(g)_\infty)\,b_F(\Phi(g)_f)\) and
  \(f_0(g) = c(\Phi(g)_\infty)\,b_{F_0}(\Phi(g)_f)\), where \(b_F\) and
  \(b_{F_0}\) are the finite tests of the extended families of \(F\) and
  of its baseline family \(F_0\).

Under these assumptions, and assuming the adelic localization statement
`GeneralLinearWeilAdelicLocalizationStatement`, the twisted orbital
integral at \(\delta\) of the positive average of \(f\) is nonzero for
every quotient measure compatible with Haar measure on the norm-one
subgroup and a right-invariant measure on the twisted centralizer that
is finite on compact sets and positive on nonempty open sets. The functions \(f\) and \(f_0\) are
hypotheses so that \(c\) need not be a single kernel. When \(c\) is a
kernel, the pulled-back tensors `cyclicAdelicTensor` satisfy both
formulas by `cyclicAdelicTensor_apply` and
`adelicTestTensor_eq_archimedeanFiniteTensor`.

The baseline test \(f_0\) uses the exterior factors \(b\) above \(p_0\)
and \(p_1\). It takes only values with nonnegative real part, by
`archimedeanFiniteTensor_extendUpperTests_re_nonneg`, and is positive at
\(\delta\), by `archimedeanFiniteTensor_extendUpperTests` and
`cyclicTestExterior_eq_archimedean`. Its orbital integral is nonzero by
the positivity lemma. `archimedeanFiniteTensor_eq_threePlaceTensor` writes both
the baseline and the original test as the product of the lower factors
at \(p_0\) and \(p_1\) with one common function. That function is the
lower factor at \(p_2\) times `cyclicTestExterior`, and it is invariant
under insertion at \(p_0\) and \(p_1\). The theorem
`normOneTwistedOrbital_ne_zero_of_replaceTwoFactors` then replaces the
two baseline lower factors by the prescribed ones.

This is the global nonvanishing step for the twisted orbital integrals of
the test functions built at split and distinguished places in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, proof of Proposition 2.7.
