# The Killing radical of a reductive matrix group

This module relates matrix reductivity to the Lie algebra criterion used
in `FixedLie` for the regular torus in Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, pp. 60–64. The argument uses
Cartan's criterion for solvability and invariance of the Killing form from
`Mathlib.Algebra.Lie`.

Let $L$ be the tangent Lie algebra of a reductive matrix group $G$ over
$\mathbb C$, and $I$ the orthogonal complement of $L$ in itself under the
Killing form. `TangentKilling.central` proves $I\subseteq Z(L)$.
Conjugation by a normalizer element induces a Lie automorphism by `act`.
The Killing form is invariant, so each such automorphism preserves $I$.
Cartan's criterion puts $I$ in the solvable radical.

By `SolvableAction.nil`, $[L,I]$ acts nilpotently on the underlying matrix
representation. Its lower central series on that representation supplies a
finite flag. Every conjugate under $G$ of a bracket $[Y,X]$ with $X\in I$
lowers this flag. `LoweringMatrices.zero` uses the absence of a nontrivial
connected normal unipotent subgroup to force the bracket to vanish.
