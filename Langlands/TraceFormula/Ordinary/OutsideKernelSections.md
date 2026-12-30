# From scalar sections to sections valued in a Levi model

In `Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel`,
`realization` puts the representation `induced` of `OutsideKernelUnitary`
in the form `Ordinary.InducingSections`. In addition to the translation
norm identity, suppose that the finite compact measure \(dk\) is positive
on every nonempty open set. Take a homomorphism \(j:N\to M\) to the
Levi and a unitary class \(\pi\) of \(N\) whose selected model acts
on its irreducible subspace by the scalar \(w(j(n))\). This allows
restriction to the norm-one subgroup when the half modulus and twist
are trivial there.

The construction uses the range of `embedSection` as the dense subspace
of the compact picture. The measure assumption implies that continuous
functions on \(K\) with the same \(L^2\) class are equal everywhere.
By the Iwasawa factorization and covariance this determines the full
section, proving `embedSection_injective`. The inverse from the range
is the linear equivalence `recover`. The formula for translating a
restricted section proves stability of the range and identifies the
recovered translate.

The map `sectionEval` evaluates this recovered scalar section and
multiplies by the distinguished unit vector in the selected model
of \(\pi\). The vector is nonzero, so evaluation as a function is
injective. Right translation acts by translating the argument. On
the left, the scalar covariance for \(i(j(n))\) gives precisely the
model action by hypothesis. These are the required section identities.
The representation itself is unchanged, so the vector integral
formulas give `realization_action`, equality with `integrated` on
every compact continuous test.
