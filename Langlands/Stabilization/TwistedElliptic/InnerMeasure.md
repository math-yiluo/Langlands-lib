# Orbitwise Tamagawa volumes on the special space for a fixed inner model

Module `Langlands.Stabilization.TwistedElliptic.InnerMeasure`, in the namespace
`Langlands.Stabilization.TwistedElliptic.Enlargement.Inner`.

Labesse (*Stable twisted trace formula*, §V.3, p. 526) normalizes the measure on the
special space `P.Space D` of an enlargement through its orbits under the adelic points
`B(A_F)` of a connected enlargement `Y : P.Inner D`. Each orbit is an open set identified
with a quotient `Stab(x)\B(A_F)`, and it carries the Weil quotient measure of a Tamagawa
measure on `B(A_F)` by the transported measure on `Stab(x)`. The predicate
`Y.Measures dx` (module `Langlands.Stabilization.TwistedElliptic.SpecialMeasure`) records
this description of a volume `dx : P.Volume D`. Its orbit condition `Y.MeasuredOrbit dx db x`
is required at every admissible point `x`, not only at one point of each orbit.

For a fixed `Y`, this module constructs a volume with `Y.Measures dx` and shows that it is
unique. Both results take as hypotheses the facts they use about the adelic groups and the
transported measures; the module does not prove these facts. It builds on the orbit maps of
`Langlands.Stabilization.TwistedElliptic.InnerOrbit`, on the open partition of
`Langlands.Stabilization.TwistedElliptic.InnerVolume`, on the gluing of measures in
`Langlands.Analysis.OpenPartitionMeasure`, and on three results on quotient measures:
`QuotientIntegration.compatibleMeasureExists` (existence),
`QuotientIntegration.conjugateMeasure` (conjugate subgroups) and
`QuotientIntegration.IsCompatible.unique` (uniqueness).

## Definitions

- `conjStabilizer hx`: if the class of `x'` equals the class of `Y.acts x h`, that is,
  `x'` lies in the coset of `x ψ₁(h)`, then the stabilizer of `x'` is
  `h⁻¹ Stab(x) h` (`mem_stabilizer_of_mk_eq`). `conjStabilizer hx` is the conjugation
  `k ↦ h⁻¹ k h` as an isomorphism of topological groups from `Y.stabilizer x` onto
  `Y.stabilizer x'`. `conjStabilizer_apply` gives its value.

## Results

- `MeasuredOrbit.of_mk_eq` (change of representative): let the class of `x'` be the class
  of `Y.acts x h`. Assume that the stabilizer of `x'` is closed and that `db` is left
  invariant. Assume also the covariance hypothesis `hcov`: if `m` satisfies
  `Y.IsTransport x m`, and `e : Y.stabilizer x ≃ₜ* Y.stabilizer x'` is the conjugation
  `a ↦ h⁻¹ a h`, then `m.map e` satisfies `Y.IsTransport x' (m.map e)`. Then
  `Y.MeasuredOrbit dx db x` implies `Y.MeasuredOrbit dx db x'`.
- `exists_measures` (existence): assume the following.
  - `T` is a countable set of admissible points whose orbits cover `P.Space D`.
  - `db` is a Tamagawa measure (`IsConnectedTamagawa db`) and is also right invariant.
  - The stabilizers of admissible points are closed.
  - At each point `x` of `T` there is a measure `m` with `Y.IsTransport x m`.
  - The covariance hypothesis holds for every admissible `x` and every `x'` in the coset of
    some `x ψ₁(h)`.

  Then there is a volume `dx` with `Y.Measures dx`.
- `eq_of_measures` (uniqueness): assume that the stabilizers of admissible points are
  closed, that at each admissible point at most one measure satisfies `Y.IsTransport`, and
  that at most one measure on `B(A_F)` satisfies `IsConnectedTamagawa`. Then two volumes
  `dx`, `dx'` with `Y.Measures dx` and `Y.Measures dx'` are equal.

All statements about volumes take the hypothesis
`hD : ∀ x, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val`, under which the
orbit maps `Y.orbitSpace hD hx` are defined.

## Where the hypotheses come from

- Closed stabilizers, and existence and uniqueness of the transported measure at each
  admissible point, are part of the conclusion of `SpecialTransportStatement` (module
  `Langlands.Stabilization.TwistedElliptic.SpecialTransport`).
- Uniqueness of the Tamagawa measure is part of the conclusion of
  `ConnectedTamagawaStatement` (module
  `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa`). Left invariance of `db`
  is part of `IsConnectedTamagawa db`, because `IsCovolume` requires a Haar measure.
- Right invariance of `db` is the unimodularity of `B(A_F)`, which holds for the adelic
  points of a connected reductive group. `compatibleMeasureExists` uses it, since it
  requires a two-sided Haar measure on the ambient group. This module does not prove it.
- The covariance hypothesis says that the transport condition does not depend on the
  representative of an orbit. `IsTransport` is defined through the stabilizer of a chosen
  representative, with boxes built from matched representations and an identification away
  from finitely many places. Conjugation by `h` changes the stabilizer, and this module
  does not derive the covariance from the definition.

## Proof of `MeasuredOrbit.of_mk_eq`

Let `m`, `ν` and `e` be the data of `Y.MeasuredOrbit dx db x`, and let
`c = conjStabilizer hx`. By `hcov`, `m.map c` satisfies `Y.IsTransport x'`. In particular
it is a right invariant Haar measure. `conjugateMeasure` is applied with the subgroups
`Stab(x)` and `Stab(x')`, the element `h⁻¹` and the isomorphism `c`, which preserves the
measures `m` and `m.map c`. It gives a homeomorphism `q : Y.Orbit x ≃ₜ Y.Orbit x'` with
`q (mk g) = mk (h⁻¹ g)`, and the quotient measure `ν.map q` is compatible with `db` and
`m.map c`. The data at `x'` are `m.map c`, `ν.map q` and the open embedding `e ∘ q.symm`.
Since `q.symm (mk g) = mk (h g)`, the embedding sends the class of `g` to the class of
`Y.acts x (h g)`, which is the class of `Y.acts x' g` (`mk_acts_of_mk_eq`). For a
measurable set `s`, `(ν.map q) s = ν (q ⁻¹' s) = dx.measure (e '' (q ⁻¹' s))`, and
`e '' (q ⁻¹' s) = (e ∘ q.symm) '' s`.

## Proof of `exists_measures`

At each point `x` of `T`, take a measure `m_x` with `Y.IsTransport x m_x`. It is a right
invariant Haar measure on the closed subgroup `Stab(x)`, and it is regular because
`Stab(x)` is metrizable, locally compact and second countable
(`Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`; the adelic group is
Polish). The measure `db` is a regular Haar measure in the same way, and it is right
invariant by hypothesis. So `compatibleMeasureExists` gives a quotient measure `ν_x` on
`Y.Orbit x` compatible with `db` and `m_x`.

The volume `dx` has the orbit topology `Y.orbitTopology hD` and the measure glued
(`glueMeasure`) from the measures `ν_x` at the representatives `orbitRep hD S` of the
orbits `S` in `orbitSets hD T hT`. These orbit maps form an open partition
(`isOpenPartition_orbitSpace` and `isOpenEmbedding_orbitSpace`). By
`IsOpenPartition.glueMeasure_image`, `Y.MeasuredOrbit dx db x` holds at each
representative, with the orbit map as embedding. An admissible point `x'` lies in the
orbit of some representative `x`. Its class lies in the range of the orbit map at a point
of `T`, which is the range of the orbit map at `x` (`range_orbitRep`). So the class of `x'`
is the class of some `Y.acts x h`, and `MeasuredOrbit.of_mk_eq` gives
`Y.MeasuredOrbit dx db x'`.

## Proof of `eq_of_measures`

Both topologies equal the orbit topology (`topology_eq_of_measures`). The two Tamagawa
measures in `Y.Measures dx` and `Y.Measures dx'` are equal by hypothesis. At an
admissible point `x`, both embeddings are the orbit map (`eq_orbitSpace`), and the two
transported measures are equal by hypothesis. The two quotient measures are then
compatible with the same pair of measures and are equal by `IsCompatible.unique`, since
the stabilizer is closed. Take the countable set `T` of `Y.Measures dx`. By
`IsOpenPartition.eq_glueMeasure` for the partition of `isOpenPartition_orbitSpace`, both
`dx.measure` and `dx'.measure` equal the measure glued from these quotient measures.
