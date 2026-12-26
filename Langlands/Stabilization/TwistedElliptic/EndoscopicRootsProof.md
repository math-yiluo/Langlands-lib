# Labesse II.4.1–2 for admissible tori

`endoscopicRoots` proves `EndoscopicRootsStatement` (module
`Langlands.Stabilization.TwistedElliptic.EndoscopicRoots`). The statement is Labesse,
*Stable twisted trace formula* (2004), §II.4.1–2, for the admissible torus of a
quasi-split chart over a field of characteristic zero.

The proof chooses a geometric datum `g : Geom T` (`nonempty_geom`) and combines:

* `Geom.orbitProperties` (`EndoscopicRootsOrbit`) for `OrbitProperties`;
* for each `κ`, `Geom.endo_reduced` and `Geom.pre_reduced` (`EndoscopicRootsSystems`) for
  reducedness, `Geom.endo_stable` and `Geom.pre_stable` (`EndoscopicRootsGalois`) for
  Galois stability, and `Geom.preCoroots_eq` for the description of the
  pre-endoscopic coroots.

## Route

The proof does not use the classification of root systems or a reduction to simple
factors. The root-theoretic part (`RootOrbit`, `RootOrbitWeyl`, `RootOrbitSystem`) works
for any automorphism of a root datum that preserves the positive system of a regular
cocharacter. A sign argument and the canonical bilinear form show that the pairing
of a root with its coroot orbit sum is `1` or `2`, and they identify the three types
of restricted roots. The orbit sums then form root data, with the reflections given
by products of reflections over an orthogonal orbit.

The geometric part supplies such an automorphism and the comparison maps. These are
the geometric root datum and its uniqueness, a twist-stable Borel pair from
admissibility, coroot lifts through the simply connected cover, descent of characters
through the norm map, descent of cocharacters through the fixed torus, and Galois
naturality.
