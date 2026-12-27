# Intertwining ratios and the outside compact subgroup

Arthur, *A stable trace formula I*, §3, p. 47, writes the global chamber
operator as the ratio of the operators from a fixed parabolic to the
chosen chamber, with the unshifted operator inverted on the left. The
comparison on p. 48 uses the outside fixed vectors. Here we derive two
consequences of that ratio in a common compact realization.

For a given relative twist and a given chamber $Q$, `Intertwiners` has a
single target space with an action of the outside compact subgroup.
For increments $\Lambda$ near zero the linear maps $J(\Lambda)$ intertwine
this action with that on the source. We require $J(0)$ injective. The
ratio identity
$$
  J(0) A_Q(\Lambda) v = J(\Lambda) v
$$
is required for all inducing sections in one neighborhood of zero. Here
$A_Q$ is `globalOp` before the scalar adjustment of `ParabolicSections`.
The source Hilbert completion and its dense space of sections come from
`InducingSections`. `Realized` asks for this data in every chamber of the
root subsystem. Existence for the global automorphic intertwiners and the
factorization and regularity in `ParabolicFactorization` are inputs.

At zero injectivity gives `Intertwiners.origin` first on sections. To prove
`Intertwiners.commute`, apply $J(0)$ to both orders of composition with an
outside compact element. The ratio identity on the section and its
translate reduces the two expressions to the target action on
$J(\Lambda)v$. Both conclusions extend by density since the chamber
operator is continuous and the compact action is isometric.
`Realized.stable` intersects the neighborhoods over finitely many
chambers. Multiplication by the correcting scalar preserves membership
in the fixed subspace.

In the reference chamber every root in the defining product selects the
constant factor one. Thus `ae_normalized_origin` follows directly from
the unadjusted factorization, evaluated at zero. For proper branches,
`ae_canonicalProper` instead applies `StableChambers` to the adjusted
family. It supplies the model on the actual fixed space for almost every
relative twist and all ambient twists, under the measure, closedness,
height splitting and realization hypotheses. Identification with a
separately specified weighted operator on a local representation is a
further step.
