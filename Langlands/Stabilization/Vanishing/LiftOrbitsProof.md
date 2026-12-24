# Free translation on global lifts

The module `Langlands.Stabilization.Vanishing.LiftOrbitsProof` proves
`LiftOrbitsStatement` as the theorem `liftOrbits`. The statement isolates the
orbit calculation of Arthur, *A stable trace formula I. General expansions*,
§9, pp. 116–117, which passes from (9.2) to the orbit contributions (9.4).
Besides the statement's imports, the proof uses `LeviCentres.separation` from
`Langlands.Stabilization.Vanishing.LeviObstructionProof`, and only for the
finiteness of the ordinary quotient.

Throughout, `B` is the family of ordinary dual Levi centres in the torus of
`D`, `A` the corresponding family on the simply connected cover in the torus
of `C`, and `P : LeviCover A B` the covering map, given on characters by
`P.p : D.Y →+ C.Y` and on torus points by `dualProjection P.p`. The joint
group `joint` is the intersection of the globally fixed intermediate centres
`central i`, and `quotient` is `joint` modulo the ambient fixed centre
`common`.

## The map (9.3) into the ordinary quotient

- `LeviCover.map_joint`: the projection of a point `z` of `A.joint` lies in
  `B.joint`. By `placedFixedCenter`, each intermediate fixed centre is the
  annihilator of `fixedEquations`. If `y` is an equation for `B.mid i`, then
  `P.p y` is an equation for `A.mid i` by `P.equations`, so `z` vanishes on
  it, which says that the projection of `z` vanishes on `y`.
- `LeviCover.centre_iff`: the projection of `z` lies in `dualCentre D` if and
  only if `z` lies in `dualCentre C`. This follows from `P.coroots`, which
  carries the set of coroots of `D` onto the set of coroots of `C`.
- `LeviCover.jointMap` restricts the projection to the joint groups, and
  `LeviCover.onQuotient` is the induced map of quotients. It is well defined
  because a point of `A.common` is central, hence has central image by
  `centre_iff`, and is fixed by the ambient action, hence has fixed image by
  `P.equivariant`.
- `LeviCover.injective`: if the image of `z` lies in `B.common`, then `z` is
  central by `centre_iff`. As a point of `A.joint` it lies in the fixed centre
  of the smallest Levi (by `central_le` for any index, which exists since `I`
  is nonempty), so `A.stable` shows that it is fixed by the ambient action.
  Hence `z` lies in `A.common`, and the kernel of `onQuotient` is trivial.

## Translation on the parameter coset

The coset `B.params s` has translating group `B.small.fixed` and is taken
modulo `B.common`.

- The private map `intoTorus` sends `B.quotient` into the torus modulo
  `B.common`. It is injective, being induced by the inclusion of `B.joint`
  into the torus.
- `LeviCentres.translate` multiplies a lift by the image of an element of
  `B.quotient`. The product stays in the coset because each point of
  `B.joint` lies in `B.small.fixed`: if the lift is the class of `s w`, the
  translate is the class of `s (w z)`. The formula for the class of a point
  `y` of `B.joint`, required by the statement, holds by definition.
- `translate_one` and `translate_mul` give an action, using commutativity of
  the torus, and `translate_free` gives freeness by cancellation and the
  injectivity of `intoTorus`.
- `translate_project`: for every index `i` and subgroup `H`, the local
  projection `B.projection s i H` is unchanged by translation. The projection
  is the identity on the torus followed by the quotient by the locally fixed
  centre of `B.mid i` under `H`. The translating point lies in the globally
  fixed centre of `B.mid i`, which is contained in the locally fixed one by
  `fixed_le_restrict`, so its class there is trivial.

## Orbit sums

`orbitSum` proves `OrbitSum act S` for a free action `act` of a finite group
`Q` on a type `X` and any finite set `S`. It takes the finite set `O` of the
orbits of the points of `S`, chooses for each orbit in `O` a point of `S` in it
(the representatives `T ⊆ S`), and shows:

- injectivity of `(x, a) ↦ act a x` on `T × Q`: equal translates have equal
  orbits, hence equal representatives, and then equal group elements by
  freeness;
- every point of `S` is a translate of its representative;
- for `f` vanishing off `S`, the sum over `S` extends by zeros to the image of
  `T × Q`, equals the sum over `T × Q` by injectivity, and splits as the
  iterated sum over `T` and `Q`.

## Assembly

`liftOrbits` takes finiteness of `B.quotient` from the first part of
`LeviCentres.separation` (which uses `B.Splits`), and finiteness of
`A.quotient` from the injectivity of `onQuotient`. It takes `onQuotient` as
the map `j`, `translate` as the action, and applies `orbitSum` to the action
of `A.quotient` through `j`. That action is free because `j` is injective and
`translate` is free, and it is an action because `j` is a homomorphism. The
orbit sum holds for an arbitrary finite subset `S` of the full coset; neither
the invariance of `S` nor the finiteness of the coset is needed.
