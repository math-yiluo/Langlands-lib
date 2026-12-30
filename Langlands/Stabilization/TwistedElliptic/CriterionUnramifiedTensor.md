# Unramified valuation units in degree two

For a finite Galois extension of number fields \(E/F\), let \(w\mid v\)
be a pair of finite places with ramification index one. Write \(D\) for
\(\operatorname{Gal}(E_w/F_v)\) and \(U_w\) for the valuation units in
\(E_w^\times\). For any free integral representation \(X\) of \(D\),
`unramified_tensor_two` proves
\[
  H^2(D,U_w\otimes X)=0.
\]
This controls the integral coefficients in the restricted product of
idèles tensored with a cocharacter lattice.

`tensor_retract_two` uses the retraction argument of
`Langlands.Stabilization.Elliptic.UnramifiedTensorNorm` in degree two.
Suppose \(U\) is a retract of \(A\), with inclusion \(i\) and retraction
\(r\), and \(A\) carries a Tate class \(a\). Include a class of Tate
degree two for \(U\otimes X\) in the cohomology of \(A\otimes X\).
`freeTensorCup` expresses its image as the cup product of \(a\) with a
Tate degree-zero class for \(X\). Applying \(r\otimes 1\) recovers the
original class. By naturality the first factor of the product becomes
\(r_*a\), which vanishes if \(H^2(D,U)=0\). The natural comparison in
positive degrees identifies this conclusion with vanishing in ordinary
cohomology.

In the application, `localTateClass` supplies the Tate class for
\(A=E_w^\times\). An invariant uniformizer gives the retraction onto
\(U_w\), and `isZero_H2_localUnits_of_ramificationIdx` supplies the
vanishing before tensoring.
