# The upper triangular Borel in the matrix model

The weights $(3,1,-1,-3)$ give a determinant-one cocharacter. Its pairing
with the root indexed by $i\ne j$ is $2(j-i)$, hence it is regular. By
`regularCocharacterBorel`, the closed subgroup representing the dynamic
parabolic is a Borel. Under the inclusion into the general linear group,
the cocharacter is the diagonal cocharacter with these weights. This follows
by evaluating the torus entries on a unit and using the zero sum of the weights.

Dynamic parabolics pull back along closed subgroup embeddings. The explicit
formula `GeneralLinear.parabolic_diagonalCocharacter` therefore identifies
membership in this Borel with vanishing below the diagonal, since the weights
are strictly decreasing. Evaluating the global sections of the field spectrum
transfers the same criterion to `coord`.
