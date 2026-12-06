# Factored determinant-weighted cuspidal spectral expansion

Let \(\chi\) be a finite-order Hecke character of a number field \(F\).
`GeneralLinearDeterminantCuspidalSpectralExpansionStatement` expands the
\(\chi\circ\det\)-weighted trace for \(\mathrm{GL}_n(\mathbb A_F)\) on the quotient
by the positive split centre and the rational points. It uses the irreducible
cuspidal Hilbert summands fixed under the character multiplier. For each fixed
summand it chooses restricted tensor factors, finite local character
intertwiners, a nonzero complex coefficient, and a finite exceptional set.
These choices are independent of the test. The intertwiners act as the identity
on the integral fixed lines away from the exceptional set.

The proposition assumes trivial archimedean component of \(\chi\). It uses a uniformly
integral family of compact open subgroups \(U_v\) containing the components of
each adele at cofinitely many places. The finite Haar measures give \(U_v\)
volume one at cofinitely many places. The proposition uses archimedean and adelic
Haar measures and assumes right invariance of the canonical Haar measure on the
adelic norm-one subgroup.

A test has a finite level \(s\), with the indicators of \(U_v\) outside that
level. The adelic test and its archimedean function must be integrable. The
global integrated operator must be trace class with cuspidal image, and each
chosen archimedean factor must have a trace-class integrated operator. Then
`HasSum` gives the weighted trace as the sum over the fixed summands. Each term
is its nonzero coefficient times the ordinary archimedean trace and the product
of finite twisted traces over \(s\) enlarged by that summand's exceptional set.
The finite tests at the added places are the indicators of \(U_v\).

The proof combines the fixed-summand expansion
`generalLinearCharacterCuspidalTraceExpansion` with the restricted tensor
factors chosen by `restrictedCuspidalTraceFactors` and the local trace products
of `generalLinearDeterminantCuspidalTraceFactorization`. The padding lemma
`restrictedSpectralTest_pad` identifies the enlarged-level test with the
original adelic test, so the fixed-summand trace equality applies termwise.
This implements the weighted spectral calculation in Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, §8.10.
