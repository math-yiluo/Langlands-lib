# Discrete trace class in relative semisimple rank at most one

Fix a connected reductive group $G$ over a number field $F$. The conclusion `CanonicalDiscreteTraceClass` concerns the discrete part of the ordinary right action on the canonical automorphic quotient and every integrable adelic test. All the results here are derived from the compact-quotient theorem or the nonzero split gradient criterion.

## The minimal Levi and rank zero

For any standard parabolic family, `compactSpace_canonical_minimalLevi` transports compactness of the norm-one rational quotient of the minimal Levi through `canonicalNormOneQuotientHomeomorph`. Thus `canonicalTraceClass_minimalLevi` follows from `canonicalDiscreteTraceClass_of_compact`. There is no rank restriction on the ambient group in this argument.

When the simple relative root set is empty, the maximal and minimal indices coincide. The top Levi maps isomorphically to $G$. To transport compactness, `compactSpace_canonical_of_rankZero` proves continuity of the induced measurable equivalence `normOneQuotientIso` by composing with the quotient projection and using continuity of the isomorphism of the norm-one point groups. Its surjectivity gives compactness on the norm-one quotient of $G$, which again passes to the canonical quotient. `canonicalTraceClass_of_rankZero` requires no additional spectral hypotheses.

## Rank one

`HasMinimalGradientFrames` asks, for each choice of induction data with Iwasawa decomposition at the minimal parabolic and maximal compact intersections with all standard Levis, for one adapted frame admitting a nonzero split gradient at that parabolic. The gradient is for the frame projected to the norm-one tangent space, as in `HasNonzeroSplitGradient`.

For a maximal split torus and a generic cocharacter with singleton simple relative root set, `canonicalTraceClass_of_rankOne` assumes this frame condition for their standard family, `InducedFormSmoothStatement` and `HeightSectionAutomorphyStatement`. It chooses a compatible compact subgroup by `StandardParabolicFamily.exists_goodCompact` using `bruhatTitsAvailability`, then chooses a smooth relative dimension and a closed matrix realization. The differential commutator theorem supplies the remaining induction data. Applying the frame hypothesis at these data permits the use of `canonicalTraceClass_of_nonzeroSplitGradient`.

`canonicalTraceClass_of_subsingleton` combines the two cases. It assumes the two analytic statements and requires the gradient condition only when the simple relative root set is nonempty. It splits into the empty case and the case where any chosen member generates the singleton set.
