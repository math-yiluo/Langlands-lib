# Separation by local character distributions

`irreducibleDistributions` is the set of distributions realized as characters
of irreducible admissible smooth complex representations in a fixed carrier
universe. Given a finite collection of distinct distributions in this set,
choose a representation realizing each. Equivalence of two chosen
representations would give equality of their distributions. The Library's
`Character.finiteFamilyLinearIndependence`, implementing Bernstein–Zelevinsky,
*Representations of the group GL(n,F), where F is a non-Archimedean local field*,
Proposition 2.19, therefore separates their coefficients on all local tests.

`finiteDimensional_of_compactCentralQuotient` starts with an open subgroup
fixing a nonzero vector in an irreducible admissible representation. The
images of its left translates cover the compact quotient by the center.
The translates representing a finite subcover carry the finite-dimensional
fixed space to finitely many finite-dimensional spaces. Their sum contains
the entire orbit because central elements preserve the fixed space, so the
orbit spanning lemma makes the sum equal to the carrier.

On such a group `isSeparatingOn_irreducibleDistributions_of_dense` first
extends a finite character relation from the tests supported in a dense open
set to all tests using `sum_distribution_eq_zero_of_dense`. This gives the
local separation needed on the regular set in the product trace comparison
of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, §§B.1–B.2.

The chart transport lemmas use the homeomorphism of left coset spaces and
`BaseChange.distribution_comp_equiv`. They carry compactness of the quotient
by the center and character evaluation through a measure-preserving group
isomorphism.
