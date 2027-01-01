# Local coordinates adapted to fibre integration

Work over a complete nontrivially normed extension $E$ of the ground field.
`Frame` records continuity at the origin, the identity value there, and a
strict derivative of the matrix entries with specified columns. `frames`
uses [regular parameters with a prescribed basis](RationalGaugeChange.md)
to achieve this simultaneously for every representation. In particular one
can restrict a representation along either homomorphism in a sequence.

Take [adapted bases](GaugeSplitting.md) in the sequence $K → B → H$ and
regular parameters $f_K,f_B$ for the first two groups. Put
$s(y)=f_B(0,y)$. The parameters in `middle` and `quotient` are

$$ (x,y)\mapsto i(f_K(x))s(y),\qquad y\mapsto π(s(y)). $$

The strict product rule at the two identity matrices adds the kernel
columns and the lifted columns. The differential of the projection takes
the lifted columns to the quotient basis. Thus both maps give the desired
frames, by functoriality of the matrix differential.

To use the gauge limit one needs open embeddings on small balls.
`Frame.chart` transports a frame through a topological group isomorphism and
compares it to a chart with the same rational basis for the closed
representation of a connected reductive group in characteristic zero.
The Gram determinant is nonzero. In `perturb`, apply the matrix retraction
of `Chart.exists_retraction` to the new parameters. This change of variables
has strict derivative the identity, so the strict inverse function theorem
gives an open embedding near zero. By continuity the new map there factors
through the old chart via this change of variables. Shrinking the ball
gives an open embedding for the new map with the prescribed tangent matrices.
