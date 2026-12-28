# Invariant equations for a central subgroup

The construction of a matrix quotient uses a finite set of polynomials in
matrix and inverse entries whose common zeros in the general linear group
are exactly the algebraic central subgroup $K$. Each polynomial is invariant
under left multiplication by $K$.

The subgroup $K$ of a reductive group is itself reductive under these
hypotheses, since every subgroup of $K$ is normal in the ambient reductive
group. Its identity component is a torus by the connected centralizer theorem
for a maximal torus. After the finite average of `TorusAverage.invariant`,
sum over representatives of the finite component group. Right multiplication
permutes these components, and the first invariance makes the choice of
representatives immaterial. This operation scales any constant on a $K$-orbit
by a fixed nonzero scalar.

For $g\notin K$ the two affine loci of $K$ and $Kg$ are disjoint. Their
vanishing ideals sum to the unit ideal, since `CountableLocus.point` would
otherwise give a common zero. Decomposing $1$ in this sum gives a polynomial
zero on $K$ and one on $Kg$. Averaging keeps the first value zero and the
second nonzero. Finally Noetherianity gives a finite subset of the invariant
polynomials vanishing at the identity which generates their ideal.
`equations` tests this ideal against the kernel of point evaluation.
