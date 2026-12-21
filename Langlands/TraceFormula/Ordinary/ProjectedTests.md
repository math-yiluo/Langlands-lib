# Hecke lifts of tests at a finite set of places

Arthur, *A Stable Trace Formula I*, pp. 13–14 and 24–25, uses extension
by the unramified unit outside \(V\), followed by a choice of norm-one
lift under the central projection. This module constructs a linear lift
on the subspace defined by that image condition.

`CentralDatum` contains the compact subgroups specifying the adelic
Hecke space, a closed central subgroup \(Z\subset G(\mathbb A)\), a
continuous unitary character ζ, and a right-invariant measure finite on
compact subsets of the kernel \(Z_1=Z\cap G(\mathbb A)^1\). `project`
is the map of `CentralFibre.projection` restricted to `D.normOne`. For
\(x\in G(\mathbb A)^Z\) it integrates \(f(zx)\zeta(z)\) over the coset
of central elements bringing \(x\) into the norm-one group, using the
specified kernel measure.

A `Level` specifies \(V\) and a compact open subgroup \(K\) of the away
group. The character is trivial on the intersection of \(K\) with the
away centre, and restriction of adelic points to \(V\) with identity
outside preserves the central subgroup. For images of morphisms the last
property follows from `CentralFibre.ofPlaces_atPlaces_mem_map`.
The definitions use `CentralFibre.localDomain`, so the allowed heights
lie in the image of the centre under the adelic height homomorphism.

`Level.space` is the intersection of two submodules of functions on
that domain. The first imposes continuity, inverse central equivariance
and compact support modulo the centre. The second is the preimage of
`project.range` under `CentralFibre.extend`, the extension by the unit
with value \(\zeta(z)^{-1}\) on \(kz\). Thus every test in this space
has a lift in the range of restriction of ordinary adelic Hecke tests.
`adelic_mem` proves the three continuous test conditions for its extension.
Identifying the image condition with the full local smooth Hecke space of
the paper requires a separate lifting and regularity argument.

The linear section in `lift` comes from surjectivity of the projection
onto its range as a map of complex vector spaces. It is chosen once for
that range, independently of \(V\) and \(K\). The section composed with
`adelic` is injective since extension by the unit is injective and
projection recovers the extension. `lift_eq` proves equality of the
chosen lifts whenever two levels give the same adelic function. It does
not assume continuity of the algebraic section.
