# Regularity of a Tamagawa volume on the special space

Module `Langlands.Stabilization.TwistedElliptic.InnerVolume`, in the namespace
`Langlands.Stabilization.TwistedElliptic.Enlargement.Inner`.

Labesse (*Stable twisted trace formula*, §V.3, p. 526) normalizes the measure on the
special space `P.Space D` of an enlargement through its orbits under the adelic points
`B(A_F)` of a connected enlargement `Y : P.Inner D`. Each orbit is an open set identified
with a quotient `Stab(x)\B(A_F)`, and it carries the Weil quotient measure of a Tamagawa
measure on `B(A_F)`. The predicate `Y.Measures dx` (module
`Langlands.Stabilization.TwistedElliptic.SpecialMeasure`) records this description of a
volume `dx : P.Volume D`. This module shows that such a volume is regular in the sense of
`Enlargement.Volume.Regular`, given that the stabilizers of admissible points are closed.
It puts together the orbit maps of `Langlands.Stabilization.TwistedElliptic.InnerOrbit`
and the gluing of measures in `Langlands.Analysis.OpenPartitionMeasure`.

All statements take the hypothesis
`hD : ∀ x, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val`, which says that
the special space consists exactly of the classes of the admissible wide points. The orbit
map `Y.orbitSpace hD hx : Y.Orbit x → P.Space D` of an admissible point `x` is defined
under it.

## Definitions

- `orbitSets hD T hT`: for a set `T` of admissible wide points (`hT`), the set of ranges
  of the orbit maps at the points of `T`, that is, the orbits through `T` as subsets of
  `P.Space D`.
- `orbitRep hD S`: a point of `T` whose orbit is `S`, chosen for each `S` in
  `orbitSets hD T hT`. `range_orbitRep` states that its orbit map has range `S`.

## Results

- `isOpenPartition_orbitSpace`: suppose that every point of `P.Space D` is the class of
  `Y.acts x g` for some `x ∈ T` and some `g` (`hTc`). Let `t` be a topology on
  `P.Space D` for which every orbit map at an admissible point is an open embedding. Then,
  for `t`, the orbit maps at the chosen representatives `orbitRep hD S`, one for each orbit
  `S`, form an open partition (`Langlands.Analysis.IsOpenPartition`) of `P.Space D`.
- `regular_of_measures`: if the stabilizer `Y.stabilizer x` of every admissible point is
  closed in `B(A_F)`, then every volume `dx` with `Y.Measures dx` satisfies
  `dx.Regular`. So `P.Space D`, with the topology `dx.topology`, is Hausdorff, locally
  compact and second countable. The measure `dx.measure` is regular, finite on compact sets
  and positive on nonempty open sets.

## Proof of `regular_of_measures`

`Y.Measures dx` provides a countable set `T` of admissible points whose orbits cover the
special space. At each admissible point `x` it also gives an open embedding `e` of
`Y.Orbit x` into `P.Space D` with `e (orbitMap g) = mk (acts x g)`, and a quotient
measure `dq` on `Y.Orbit x`, compatible with the stabilizer, with `dq s = dx.measure (e '' s)`
for measurable `s`. By `eq_orbitSpace`, `e` is the orbit map `Y.orbitSpace hD hx`. The
measure `dq` is regular and positive on open sets, by `IsCompatible.regular` and
`IsCompatible.isOpenPosMeasure`.

Since `T` is countable, so is the set of orbits `orbitSets hD T hT`, and by
`isOpenPartition_orbitSpace` the orbit maps at the representatives form a countable open
partition for `dx.topology`. By `IsOpenPartition.eq_glueMeasure`, `dx.measure` is the
measure glued from the measures `dq` at the representatives. Each orbit
`Stab(x)\B(A_F)` is Hausdorff because the stabilizer is closed (`leftQuotient_t2Space`),
and it is locally compact (`leftQuotient_locallyCompactSpace`) and second countable
(`TraceFormula.leftQuotient_secondCountableTopology`). The properties then pass to
`P.Space D` and to the glued measure by `IsOpenPartition.t2Space`, `locallyCompactSpace`,
`secondCountableTopology`, `regular_glueMeasure` and `isOpenPosMeasure_glueMeasure`.
Finiteness on compact sets follows from regularity.
