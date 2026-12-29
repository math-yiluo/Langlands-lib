# Hasse principle for classes coming from the simply connected cover

Let \(F\) be a number field, \(G\) connected reductive, \(d:D\to G\)
its derived subgroup and \(\pi:C\to D\) the simply connected cover.
`Adelic.isTrivial_map_cover` takes a \(C\)-cocycle \(\xi\) on
\(\operatorname{Spec}\overline F\) over \(F\). If its image in \(G\) is
trivial at every place, this image is globally trivial. The conclusion
concerns the class in \(G\) and makes no assertion about triviality in \(C\).

This result extends the argument for a simply connected derived group in
`GroupScheme.Rational.DerivedQuotientHasseKernel` to the projected classes
that occur in the inner-form obstruction calculation of Labesse §IV.2.

## Factorization through a z-extension

Choose a z-extension \(p:H\to G\) by `zExtensionExistence`. Its derived
subgroup \(j:D'\to H\) is simply connected. The induced map \(D'\to D\)
is a central isogeny by `IsDerivedSubgroup.isCentralIsogeny_map`, since
the kernel of \(p\) is central. `SimplyConnectedHomLift.liftHom` lifts
\(\pi\) through that isogeny. Thus `exists_derived_lift` gives
\(r:C\to D'\) with \(p j r=d\pi\). The image of \(\xi\) under \(jr\)
is locally trivial by `Adelic.zExtension_locallyTrivial`.

## The torus quotient

`isTrivial_map_derived` handles the case of an inclusion of a simply
connected derived group. Apply `cocenterQuotientExistence` to form
\(H\to Q=H/D'\). The kernel is smooth and simply connected, so the
quotient map is smooth. A maximal torus of \(H\) surjects onto \(Q\)
by the product theorem for the derived subgroup and a maximal torus.
Every value of the cocycle in \(H\) comes from \(D'\), hence its image
in \(Q\) is the identity. These are precisely the inputs to
`Cocycle.isTrivial_of_isTrivial_map_torus`. Project the resulting
trivialization through \(p\) to obtain the assertion for \(G\).
