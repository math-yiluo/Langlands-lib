# Dimension from centered families of induction equivalences

`RGroup.WeylInducedDimensionStatement` concerns a semistandard parabolic
with cocharacter presentation in a connected reductive group over a
nonarchimedean local field. The inducing representation $\pi$ is irreducible,
admissible and square integrable modulo the chosen split component of the
Levi. Use the compact picture given by `CompactData` and choose a compact
lift for every relative Weyl class carrying the Levi to itself. The finite
set of these classes is called $W$ in the statement.

Write $I$ for normalized induction, $\pi_z$ for the literal unitary twists
in torus coordinates, and $B_i$ and $B_{i,z}$ for the pullbacks of $\pi$
and $\pi_z$ by the Levi automorphism for the lift of $i$. For each $i$ assume
induction equivalences

$$U_i:I\pi\longrightarrow I B_i,\qquad
 U_{i,z}:I\pi_z\longrightarrow I B_{i,z}.$$

For any fixed compact-picture input extend it to $I\pi_z$, apply $U_{i,z}$
and evaluate at the group identity. The resulting vector lies in the
original inducing carrier. Require that its pairing with every algebraic
dual vector be continuous on a neighborhood of the trivial parameter
common to all tests for $i$. At that parameter require equality of the
vector with the corresponding evaluation using $U_i$ on the untwisted
induction.

Let a finite group act projectively by linear isometries on a complex
normed space linearly identified with $I\pi$. Assume each operator is
proportional by a nonzero scalar to some $U_i$ followed by the induction
of an equivalence $B_i\simeq\pi$, under this identification. The assertion
is that any choice of representatives modulo the subgroup acting by
scalars gives linearly independent operators. The dimension of the span
of all operators equals the order of the scalar quotient.

This is an internal criterion for the dimension step in the R-group
construction. Its hypotheses come from separating the continuous choice of
induction equivalences from the projective action on a single fiber.
`WeylBranchAnglesStatement` and `WeylOrbitCompressionStatement` provide the
phase and Jacquet conditions for applying `WeylFixedDimensionStatement`.
The statement does not identify the scalar subgroup by a root criterion.
