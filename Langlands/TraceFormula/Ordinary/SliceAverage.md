# Central average of a sum of translated traces

For a disjoint family `S` of selections inside a spectrum `s`, let `S.covered`
be their union. `S.partition` uses exactly the same sets with this smaller
ambient spectrum. The distinction matters when a lift of a test acquires
outside invariance only after central projection.

Assume the translate estimates on `s` for the original lift. For every central
translate, `TraceFamily.translated_slices` gives an absolutely convergent
series of individual traces with sum equal to the trace on `S.covered`.
This follows by restriction of the estimates, stability under central
translation and `trace_slices` for the partition.

Take a central subgroup, a subgroup acting trivially on every representation
in the family, a right invariant probability on the left quotient, and a
continuous unitary character trivial on the smaller subgroup. Suppose the
selections cover every class in the central support with nonzero character
value on the lift. `TraceFamily.average_slices` proves integrability of the
translated series multiplied by the projecting character on this quotient.
Its integral is the projected trace on `s`.

Indeed, replace each translated series by its sum on the union. Integrability
then follows from `projected_expansion`. Applying `projected_slices` to the
partition and to the original selections gives the same series of projected
traces. Uniqueness of its sum identifies the projections. The argument uses
no coverage hypothesis for classes with the wrong central character.
