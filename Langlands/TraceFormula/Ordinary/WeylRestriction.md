# Exhaustion of the retained transpose by Weyl translates

This module gives a sufficient condition for the Weyl sum in the
general-position description following (3.12) in Arthur, *A stable
trace formula. I. General expansions*, §3, p. 46. It concerns
`Conull.families` with normalized axes and radial affine parameters.

`WeylInduction.Separation` compares two entire inducing families only
when two of their affine charts are identified by a fixed linear
isometry. It requires that the inducing points agree along this
isometry with a single Weyl translate, or that the two induced
multisets be unequal almost everywhere. This is an additional
representation-theoretic condition on the original families.

For each pair of charts, injectivity makes the identifying isometry
unique if it exists. Countability permits all the resulting
almost-everywhere conditions to be imposed simultaneously in
`ae_separation`. Each retained occurrence of the generic branch value
has singleton induction, by `GeneralOn`. Its multiset therefore equals
that on the original branch, and `AffineParameters.matching` furnishes
one of the identifying isometries. `ae_exhaust` deduces that its
inducing point is a Weyl translate.

The embedding of Weyl cosets from `WeylInduction` is consequently
surjective almost everywhere, since the inducing point determines
the unique copy in a singleton multiset. This proves `ae_regular`,
including the transport of the discrete and outside factors.
`ae_weight` cancels the Weyl cardinal against the Weyl weight, giving
the original outside sum as the coefficient of the retained families
almost everywhere along the branch.
