# The identity trace on a compact open corner

`TraceDensity.exists_corner_spectrum` obtains a probability measure and a
continuous family of star-preserving characters $\chi_x$ of the commutative
corner such that the integral of $|\chi_x(f)|^2$ is
$\operatorname{Re}((f^*f)(1))$. The group has a Borel Haar measure invariant
under right translation and inversion, and the compact open subgroup $K$ has
mass one.

The implementation first constructs the permutation representation on
$\ell^2(I,\mathbb C)$ for an arbitrary group action on $I$. A permutation
preserves summability and the inner product by reindexing, and sends the
vector supported at $i$ with value one to the corresponding vector at $gi$.

On the fixed vectors of a closed invariant subspace of a unitary representation
$\rho$, `fixedStar` gives the corner action by bounded operators from
`Langlands.Representation.Hecke.UnitaryCornerCharacter` the structure of a
unital star homomorphism. The algebra laws follow from the smooth corner
action. The pairing with the operator of $f$ is the integral of
$f(g)\langle x,\rho(g)y\rangle$. Conjugation, the substitution $g\mapsto g^{-1}$,
and invariance of the inner product give the adjoint law.

Take the whole permutation space for $I=G/K$. The unit vector at the identity
coset is fixed by $K$ and has matrix coefficient $1_K$. Pairing with the
operator of $f$ therefore integrates $f$ over $K$, giving $f(1)$ by invariance
and the mass assumption. Applying `exists_moment_spectrum` to this vector
proves the assertion.
