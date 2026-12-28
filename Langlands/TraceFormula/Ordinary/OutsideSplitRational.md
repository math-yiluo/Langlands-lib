# A single possible radius for the rational split torus

Let $T$ be the split diagonal torus of $\mathrm{SL}_2$ over $\mathbb Q$.
For an ordinary discrete component $D$ of $T$, `rationalRadius D` is the
radius of the augmentation character in its Cartan frame.
`radius_eq_rationalRadius` proves that $D$ has empty support at every other
radius. This is a bound on the radii in the outside coefficient sum. It
requires neither the existence of a supported class nor a numerical formula
for the radius.

The result follows from the canonical decomposition and the character
calculation in `OutsideAugmentation`.

1. For any connected reductive group, `finite_projection` applies
   `RepresentationGrowth.finite_positivePointMap` to the positive central
   factor in `intrinsicNormOneDecomposition`. Hence the second factor has
   the same finite projection as the original group element.
2. In the torus coordinate of `OutsideSplitLevels`, a rational idele with
   finite part one is the inclusion of its real coordinate by
   `RationalIdeleSign.realInclusion_mul_finiteInclusion`. Its absolute value
   is the ordinary absolute value of that coordinate, since the sole infinite
   place is real. The norm-one condition gives absolute value one by
   `heightChart_log` and `characterLog_eq_zero_iff`. If its real coordinate
   is positive, the element is therefore one (`rational_norm_one`).
3. On infinite points included in the full group, the norm-one projection
   has finite part one. Its real coordinate is positive near the identity
   by continuity. This gives `rational_projection`. Applying
   `radius_of_projection` to the radius membership in the definition of
   discrete support finishes the proof.
