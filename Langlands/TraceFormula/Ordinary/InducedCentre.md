# Ordinary induced actions factor through the norm-one projection

For the inducing parabolic `X` of `ProperLevi.InductionData`, take a
`RealizedAction` with trivial auxiliary character. `normOneInduced` restricts
its representation to $G(\mathbb A)^1$. The theorem `normOneInduced_projection`
recovers the original representation by composition with
`RestrictionSplitCentre.canonicalNormOneProjection`.

## Central lift

`exists_inducing_centre` factors the canonical split torus of $G$ through
the given Levi by `ParabolicRootPresentation.exists_levi_factor_of_isCentral`.
The resulting map to the Levi is central because the Levi inclusion into
$G$ is a monomorphism. Hence the map factors through the split component
of the Levi. Functoriality of the intrinsic positive subgroup gives a lift of
each ambient positive central point to the positive centre of the Levi.
`parameterPower_halfModulus_map_of_isCentral` shows that the normalized
half modulus is one there. This argument uses the split torus factorization
of `Langlands.Global.AdelicEisensteinCentralCovariance` directly on the
inducing group.

## The Hilbert action

On the dense subspace of forms, evaluation converts right action into right
translation. Centrality converts right translation into left translation.
The central transformation law of `InducingParabolic.IsSectionModel`, applied
to the lift just constructed, gives back the original function. Injectivity
of evaluation gives equality on forms, and continuity from preservation of
the norm extends it to the whole space. This proves `induced_centre`.

The decomposition `exists_canonicalSubgroup_mul_projection` now proves the
factorization of the representation. `induced_lift` applies the same
invariance to `ordinaryDatum.lift`, including the trivial character twist
used in the normalized operators. The argument works for every realized
ordinary action of this kind and makes no assertion of existence of a
realization or a standard intertwiner.
