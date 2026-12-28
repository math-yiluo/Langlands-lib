# Character evaluation on an enlarged adelic orbit

`adelicOrbitPairing` proves `AdelicOrbitPairingStatement` from `KappaOrbitGeometry`.
It is the continuity input for the character in the κ-orbital integral.
Fix a torus resolution `R` satisfying `R.Abelianization`, a connected enlargement
`P` satisfying `P.Comparison`, and one invariant representative `x`. For every
adelic point `g` of the enlarged group `H`, the hypothesis on `b` gives a coset
presented by `x` times the scalar extension of `g`, with class `b g`.
The proof establishes continuity of `b` itself.

## Two translations

Write `C` for the simply connected derived cover of the original group, `d`
for its composite into `H`, `t` for the enlarged maximal torus inclusion and
`v` for the map from that torus to the quotient torus of `R`. On adelic points
the two translation formulas give

\[
 b(g\,d(X)\,t(s))=b(g)\,\operatorname{adelicEdge}(v(s)).
\]

* `orbit_mul_cover` uses the fact that `d` factors through the original group.
  The lifted point there has trivial ambient class by `hasAmbientAb_cover`.
  The comparison identifies the coset presented after multiplication with
  the translated coset, so the translation law and uniqueness in
  `R.Abelianization` give equality of classes.
* For `orbit_mul_torus`, choose a factorization of the representative using
  `R.Abelianization`. The scalar extension of `s` is Galois fixed, so right
  multiplication leaves the left Galois discrepancy unchanged. In
  `Factors.mulTorus` the cover factor, the discrepancy factors and the two
  defect cochains can all be retained. `Factors.represents_mulTorus` verifies
  that the representing triple is multiplied by the cycle with first two
  coordinates trivial and last coordinate the scalar extension of `v(s)`.
  Applying `classOf` gives the edge factor. Uniqueness identifies both
  computed classes with the values of `b`.

## Continuity on the group

`ambient_derivedCover` uses `AdelicPair.local_product` to exhibit the original
subgroup as a central factor of `H`. Applying `CentralFactor.derivedCover`
with the identity open immersion shows that the same cover works in `H`.
Thus `adelicCoverTorusProductNhds` gives a neighbourhood of the identity in
the image of the continuous product map `p` sending `(X,s)` to `d(X)t(s)`.
The translation formula and `continuous_adelicEdge` give continuity after
composition with every left translate of `p`.

`continuous_of_mul_comp_of_range_mem_nhds` extends the compact covering
argument of `AmbientContinuity` to functions on a group. Since the parameter
space is σ-compact and the target group of `p` is Hausdorff and Baire, one
compact piece has image with a nonempty interior. Fix a point of that interior.
For each left translate of `b`, take an open neighbourhood of its value there.
The part of the compact piece mapping outside that neighbourhood under the
composite has closed image under `p`, missing the chosen point. Removing this
image from the interior proves continuity at that point. Varying the translation
now gives continuity of `b` at every point of the group.

Finally `adelicOrbitPairing` composes `continuous_orbit_class` with the
continuous projection to adelic-class coefficients and the continuous
character `κ`.
