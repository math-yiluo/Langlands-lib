# The endoscopic Weyl group inside the ambient Weyl group

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylInclusion`, namespace
`Langlands.Stabilization.TwistedElliptic.EndoscopicTorus`.

## Main result

`endoWeyl_le_weyl (hO : T.OrbitProperties) (κ) : T.endoWeyl κ ≤ T.weyl`. The group generated
by the endoscopic reflections lies in the image of the twist-fixed ambient normalizer. This is
the second clause of `EndoscopicTorus.Comparison`.

## Proof

- `OrbitRoot.endoPair_pairing`: for an orbit root `b`, the pairing of the endoscopic pair
  `b.endoPair` is `b.scale` times the pairing of the orbit sum `b.rootSum` with the coroot
  `b.dual ≫ r`. The normalized root `b.normRoot` composed with the norm is the orbit sum
  (`b.norms`).
- `OrbitRoot.scale_mul_latticePairing`: by `T.OrbitProperties`, that number is `2`.
- `OrbitRoot.norm_comp_reflection`: the norm intertwines the reflection
  `latticeReflectionIso` of `b.endoPair` with
  `N - (b.scale • b.rootSum) ≫ (b.dual ≫ r) ≫ N`.
- `exists_latticePairing_orbitSum_ne_zero`: every orbit sum of a geometric root pairs
  nontrivially with some cocharacter, namely the coroot of its orbit root. The root is the
  root of a unique `T.Root` (`T.OrbitProperties`), which has descended orbit sums, and the
  scale times the pairing is `2`.
- `Root.scale_eq`: the scale is `1` or `2`.
- `reflection_mem_weyl`: the reflection of each endoscopic pair lies in `T.weyl`.
  `WeylFolding.exists_fold` applies to the base-changed torus `geomT`, its twist and
  `N = geomTorusMap T.norm` (`geomTwist_comp_norm`). It gives a normalizing point whose
  automorphism `σ` commutes with the twist and satisfies
  `σ ≫ N = N - (s • S) ≫ α^∨ ≫ N`, which by `OrbitRoot.norm_comp_reflection` is `N`
  followed by the endoscopic reflection. `carries_of_isNormalizingPoint` then shows that the
  point carries the torus to itself through the reflection.
- `endoWeyl_le_weyl`: the generators lie in `T.weyl`, so the generated subgroup does too.
