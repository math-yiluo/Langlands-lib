# Invariant form and Jacobson–Morozov over the original field

`raoLieStructure` uses `hasCentralRadical_of_isConnectedReductive`
to split the Lie algebra as the direct sum of its center and derived
algebra.

## The form

`RaoLie.exists_form` adds to the Killing form the coordinate pairing
obtained by projecting to the center along the derived algebra. Pairing
with each central basis vector recovers the corresponding coordinate of
the projection. Hence a vector in the left radical has zero projection
and belongs to the radical of the Killing form, which equals the center.
This proves nondegeneracy over the ground field, even when the coordinate
pairing has isotropic vectors. The projection annihilates brackets, and
every Lie automorphism fixing the center pointwise preserves it.

For a central vector the Lie algebra of its stabilizer is the whole Lie
algebra, by the bracket formula for the adjoint differential.
`RaoLie.smul_center` uses Cartier smoothness and connectedness to conclude
that the closed stabilizer is the whole group. Applying the preceding
invariance result to rational conjugation gives the group invariance.

## The triple

Write \(X=z+d\) with \(z\) central and \(d\) in the derived algebra.
Applying the hypothesis to the adjoint representation in finite coordinates
gives nilpotence of \(\operatorname{ad} X=\operatorname{ad} d\).
Its restriction to the derived algebra remains nilpotent. That algebra
has nondegenerate Killing form, so if \(d\ne0\),
`Langlands.Algebra.jacobsonMorozov` gives a triple there.
`RaoLie.derived_triple` takes its image in the original Lie algebra.

`RaoLie.center_component_zero` uses a closed linear embedding with
differential \(D\). The endomorphism \(D(d)\) is nilpotent. For \(d\ne0\)
it has weight two under the commutator with \(D(H)\) from the triple.
The commutator acts on its \(n\)-th power with weight \(2n\).
If all powers were nonzero there would be infinitely many eigenvalues
on a finite-dimensional space, as formalized in
`RaoLie.nilpotent_of_weight_two`.

Now \(D(X)\) and \(D(d)\) are commuting nilpotents, so their difference
\(D(z)\) is nilpotent. Its span lies in the tangent image and is
annihilated under brackets with that image. The trivial unipotent
radical criterion `MatrixRepresentation.eq_one_of_nilpotent_normalized`
therefore gives \(z=0\) in the additive tangent space. This identifies
\(X\) with \(d\) and proves the asserted alternative.
