# One real variable at each maximal parabolic

For a simple relative root $\alpha$, `omitRoot fam α` indexes the maximal
standard parabolic $P_\alpha$ with Levi roots $\Delta\setminus\{\alpha\}$.
`MaximalRootOrbits fam A` requires a section $d_\alpha$ of the $\alpha$
logarithm in the positive torus with all other simple-root logarithms
zero. For each $\alpha$ the functions
\[
 r\longmapsto \varphi_{P_\alpha}(d_\alpha(r)g),\qquad
 \varphi\in A,\quad g\in G(\mathbb A),
\]
must lie in one finite-dimensional complex space of functions on the real
line. The section and space can vary with $\alpha$. The positive torus is
mapped into the ambient adelic group. All constant terms are unnormalized.

## Reduction

`MaximalRootOrbits.uniform` assumes that the forms come from continuous
rationally invariant functions and that the full-group constant terms have
one common finite list of exponents with bounded polynomial degrees. It
gives common bounds on list length and degree for all standard parabolics.
The parameters themselves can depend on the parabolic.

1. At $P_\alpha$, combine the bound inherited from the full group with the
   bound on $d_\alpha$ by `FiniteScalarOrbits.of_rootSection`. The result
   gives a common list by `finiteScalarOrbits_iff_orbitListAt`.
2. Descend in the finite order of Levi root sets. For $J\subsetneq\Delta$
   choose $\alpha\notin J$. The list at $J\cup\{\alpha\}$ bounds the
   scalar orbits of the $J$-constant terms along its split component.
   The list at $P_\alpha$ gives a second bound for these same constant
   terms, since $J\subseteq\Delta\setminus\{\alpha\}$. Restrict this
   second bound along a root section by `IsRootSection.along`. The section
   lands in the ambient image of the split component of $P_\alpha$ by
   `exists_splitPoint_of_log_zero`. The product argument gives the full
   bound at $J$, hence a list. This is `orbitLists_of_maximal`.
3. Apply `uniform_orbitLists` over the finite index set.

Conversely, lists at the maximal parabolics suffice for the required
one-variable bounds by restriction along the sections of `exists_rootSection`.

## Application to the discrete spectrum

`properOrbitLists_iff_maximalRootOrbits` applies both directions to the
square-integrable elliptic eigenforms at each compact open finite level
and each eigenvalue window $[1,L]$. Their continuous representatives come
from the defining eigenvalue equation. `orbitListAt_top` supplies the
full-group list with parameter zero. The equivalence also covers the
empty simple-root system.

`residualConstantTerms_of_maximalRootOrbits` composes this equivalence with
`residualConstantTerms_of_properOrbitLists` for the family determined by a
maximal split torus and generic cocharacter. The one-variable bound remains
an assumption for each adapted frame and level. The argument is a reduction
using the constant-term transitivity and split-orbit results in
`ScalarOrbits` and `SplitProduct`.
