# Intersecting dense matrix families

For a connected matrix group $G$, the ideal of polynomials vanishing
on its matrix entries is prime. If a product vanishes and its first
factor is nonzero somewhere, `PolynomialDensity.dense_eval` gives a
dense set where the second factor vanishes. Continuity finishes the
argument.

A `Family` consists of matrices in $G$ with entries in a finitely
generated algebra of functions on the index set. Its density condition
says that equations on all members of the family hold throughout $G$.
Substitution therefore induces an injection from the matrix coordinate
ring of $G$ into that algebra. `Family.common` applies
`CommonSpecialization.overlap` to the two injections for two such
families. It gives complex specializations at which all matrix entries
agree. Further control of the specialized matrices comes from choosing
the generators of the function algebras.
