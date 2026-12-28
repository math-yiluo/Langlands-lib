# The trivial obstruction at a rational prenorm

`rationalBasePoint` proves `RationalBasePointStatement` in `SpecialSpaceInputs`.
This is the base point computation for the comparison in Labesse, *Stable
twisted trace formula: elliptic terms* (2004), V.3, pp. 525–526, using
the obstruction of IV.2, pp. 513–514.

For the given translator $w$, the discrepancy of its diagonal is the
diagonal of the translated cochain. Split this cochain with
`LPair.exists_centre_factor`. The two subgroup facts it needs are
`QuasiSplitChart.stable_le_J_of_pair` and
`QuasiSplitChart.centerJ_of_commute_I`. The stable factor maps into the
enlarged stable group. Choosing its lift as a function of the value of
the cochain preserves local constancy. The translation equation gives
the transporter equation by compatibility of the adelic chart with
rational points.

Use `RationalGeometricFactors` to factor both $w$ and the stable cochain
on geometric points. Take the cover and torus factors diagonally, once
again making the choices as functions of the values. For the inner
cochain use `geometricCoverFactorization`. This gives a factorization
of the specified transporter.

`transporterClassStatement` supplies continuous solutions of the stable
and ambient defect equations for this factorization. Every lifted
conjugation in those equations has diagonal result. Indeed, specialize
a local lift over the algebraic closure, use it to compute the conjugate,
and apply `TransporterConcrete.lifted_unique` using the central kernel
property. The equations then give diagonal images of the defects under
the covering torus inclusions. The inclusions are closed, so
`RationalGeometric.diagonal_of_map` makes the defects themselves
diagonal. Their two projections and the projection of the ambient
torus factor to the quotient classes are all trivial. The resulting
triple is the identity cycle and its class is the identity.
