# Character evaluation at a splitting field

For a torus \(T/F\) split by a finite Galois extension \(E/F\), let
\(Y_E=X_*(T_E)\). `ClassTwo.form` pairs a rational character after
base change with elements of \(Y_E\). Equivariance of the lattice
pairing makes the resulting form Galois invariant.

`form_bijective` identifies these forms with \(X_F^*(T)\). Perfection
of the split pairing first gives a unique character over \(E\) for each
form. Invariance of the form forces invariance of the character by
injectivity of the pairing. The character descends by
`galoisInvariantLattices`.

`value` sends \(y\) to the homomorphism
\(\chi\mapsto\langle\chi_E,y\rangle/d\bmod\mathbb Z\).
`value_tower` uses compatibility of the lattice pairing with tower
extension to show that scaling both numerator and denominator by the
same positive integer preserves this homomorphism.

For \(d=|\operatorname{Gal}(E/F)|\) and \(y\) invariant, the vanishing
criterion of `CentralNormDuality` gives exactly the norm condition
(`value_zero_iff`). Allowing arbitrary positive \(d\) realizes every
homomorphism to \(\mathbb Q/\mathbb Z\) with invariant numerator
(`exists_value`). These are the two lattice inputs to degree-two
duality.
