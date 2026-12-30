# The central lifting defect in an induced torus

Let \(m:A\to G\) be a central isogeny over a number field \(F\), and let
\(L/F\) be finite Galois. A coefficient lift of a locally trivial
\(G\)-cocycle has a multiplication defect with values in \(\ker m\).
`HasseFinite.induced_defect` proves that its image under any homomorphism
\(j:\ker m\to Z\) is a two-coboundary when \(Z\) is induced and split by
\(L\).

Use `inducedTorusWeilDecomposition` to write \(Z\) as the Weil restriction
of the multiplicative group for a product of intermediate fields \(B_i\)
of \(L/F\). Commuting tensor product with this finite product and passing
to units gives the coordinates
\[
  Z(L)\simeq\prod_i(B_i\otimes_F L)^\times .
\]
The construction works over any test algebra. Its naturality, checked on
pure tensors and extended by addition, gives a group-scheme map to the
Weil restriction for each \(B_i\) by `Corepresented.groupSchemeMap`.
On coefficients the Galois action in each coordinate acts on the
second tensor factor.

Compose \(j\) with each of these maps. The result lies in the scope of
`IsCentralIsogeny.kernelTensorObstruction_eq_zero`, which uses Shapiro's
lemma and local triviality. The associated zero class supplies a cochain
\(a_i\) whose differential
\(\sigma(a_i(\tau))a_i(\sigma\tau)^{-1}a_i(\sigma)\) equals the
corresponding coordinate of the defect. Apply the inverse coordinate
equivalence to the family of cochains. Equivariance and injectivity show
that the resulting \(Z(L)\)-valued cochain has differential equal to the
full image of the defect.
