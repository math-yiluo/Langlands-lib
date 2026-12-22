# Disjoint selections of the discrete spectrum

This is a summation argument for comparing the character expansion of
Arthur, *A stable trace formula I*, §3, pp. 39–40, (3.5)–(3.6), with
traces organized by additional spectral labels. It applies to the
weighted families of `TraceFamily` on an arbitrary group in that module.

`SpectralSlices s I` assigns a subset of the unitary spectrum \(s\) to
each index in \(I\). Membership determines the index uniquely.
`SpectralSlices.hasSum` needs coverage only where the given scalar
summand is nonzero. Forgetting the index injects the disjoint union into
\(s\), so restriction to the union preserves the sum. `HasSum.sigma`
then sums the individual series over the indices.

`estimated_mono` uses the same scalar approximants on a smaller spectrum.
The closed sum of the selected isotypic parts decreases, and so does each
translate space, since the relations on the translates have not changed.
This preserves finite dimension and the rank bounds. `trace_slices` applies
the character expansion to each resulting trace. A class with vanishing
coefficient or vanishing character value needs no index.

`projected_eq_trace` identifies central averaging on the principal
quotient with selection by central character, by uniqueness of the
character sum. For `projected_slices` one restricts the entire family
of sets to this character and uses the projected expansions, with the
same invariant probability measure on the quotient throughout. The
resulting complex `HasSum` identities imply absolute summability.
