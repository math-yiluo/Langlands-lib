# The exponential of the fixed centre

For `A : GlobalData F D` over a number field, let \(M\) be the
character module of the ambient dual centre, \(\Gamma\) the absolute
Galois group and \(X=M_\Gamma/(M_\Gamma)_{\rm tors}\). This finite
free lattice is `A.G.splitLattice`. In `SplitExponential`, the map
`point` pulls a complex point on \(X\) back to \(M\) and uses
`A.G.eval.symm` to view it in the centre. The quotient map is
surjective, hence `point` is injective.

The map `atLog` first applies the exponential of `PeriodSpace` to a
logarithm in basis coordinates, then applies `point`. The inducing
property of `A.G.eval` reduces continuity to continuity of individual
evaluations. By `exponential_eq_zero` and injectivity of `point`,
the kernel consists exactly of the coordinates of integral functionals
on \(X\).

`neutral_iff` identifies the image in the matrix group with the
identity component of `fixedG L`. Indeed, the pulled-back characters
are invariant, hence fixed by `fixedCoordinates`. Connectedness of
the logarithm space puts the image in the identity component.
Conversely, `fixedCoordinates` takes the identity component into
the identity component of the fixed dual. By `componentDuality` its
characters vanish on torsion coinvariants. This gives a character on
\(X\), which has a logarithm because \(X\) is free.

`toNeutral` restricts the exponential's codomain to this image.
To prove `open_toNeutral`, lift each basis element of \(X\) to \(M\)
and evaluate on that lift. The resulting continuous coordinates
separate points, since the exponential covers the identity component
and linear maps on \(X\) are determined by the basis. The criterion
`PeriodSpace.open_of_coordinates` therefore gives openness.
