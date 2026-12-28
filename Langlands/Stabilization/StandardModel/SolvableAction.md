# The commutator with a solvable ideal

This auxiliary argument supplies a nilpotence result for the regularity of
tori in the comparison of Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8, pp. 60–64. It uses Lie's theorem as formalized in
`Mathlib.Algebra.Lie.LieTheorem`.

Let $I$ be a solvable ideal of a complex Lie algebra $L$ and $V$ a
finite-dimensional $L$-module. `SolvableAction.nil` proves that $[L,I]$
acts nilpotently on $V$.

For $V\ne0$, Lie's theorem gives a nonzero common weight space for $I$.
`weightSpaceOfIsLieTower` makes it an $L$-submodule. Elements of $I$ act
there by scalars, so the kernel of the action on this submodule contains
$[L,I]$. Induct on the dimension bound for $V$. An element of $[L,I]$
has a power carrying $V$ into this weight space because it acts nilpotently
on the quotient. One further application kills the image. The final step
uses Engel's theorem in `LieModule.isNilpotent_iff_forall'`.
