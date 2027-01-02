# Square-integrable extensions along a rank-one ray

The aim is to realize the functions in `GrowingExtension` as vectors of the canonical automorphic Hilbert space. The input function is finite-plot smooth and rationally invariant with adelic uniform moderate growth for a closed matrix realization of positive size. The argument permits a continuous exterior multiplier vanishing above two and an arbitrary complex interior coefficient.

`normOneLift` transports a norm-one quotient vector through the inverse of the measure-preserving homeomorphism with the canonical quotient. The pullback calculation in `normOneLift_pullback` recovers the original class.

`exists_truncation_memLp` applies `iwasawaTruncationRapidDecay` at sufficiently high truncation parameters. The estimate on representatives at exponent zero gives a uniform bound on a representative of each class. Rational invariance transfers the bound to the quotient section. Measurability comes from the invariant descent of the locally bounded measurable truncation, and the quotient measure is finite.

In rank one, `rayExtension.exists_representative` uses the estimate from `RayBlend` with ordinary truncations at the base and two units farther along the ray. `exists_rayExtensionL2` combines their common height threshold with the one for disjoint minimal cutoffs. Positivity of the direction ensures that the second parameter meets the threshold whenever the base does. The resulting threshold is independent of the function, the direction, and the multiplier.

`RepresentsRayExtension.fixed` transfers right invariance under a given compact-group element from the original function to its represented extension, using right translation of the constant term, invariance of height and compatibility of norm-one pullback with the right action. The weak differential equation for the extension is a separate issue.
