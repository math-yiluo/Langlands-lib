# Weighted counts of free finite-level orbits

Let \(\Lambda\) be a discrete subgroup of a second-countable locally compact Hausdorff group \(G\),
and let \(K\) be a compact open subgroup of \(G\). Give \(K\) mass one
and use counting measure on \(\Lambda\) in the compatible quotient
measure on \(\Lambda\backslash G\) with its Borel σ-algebra. Suppose a left \(\Lambda\)-invariant
and right \(K\)-invariant complex function is nonzero on finitely many
double cosets. If \(K\) has trivial stabilizer at each of those cosets
in \(\Lambda\backslash G\), the descended function is integrable and
its integral is the sum of its values over the double cosets.

The proof decomposes the descended function into constant functions
on the open double coset slices, extended by zero. By
`IsCompatible.measure_compactOpenDoubleCoset`, the mass of each slice
is the mass of \(K\) divided by the counting mass of the conjugate
intersection. Triviality of the stabilizer makes each contributing
slice have mass one. The finite sum of these indicators gives the
count with one copy per orbit.

If the function is left invariant under a closed subgroup \(H\) containing
\(\Lambda\), the theorem `finsum_freeFiniteLevelOrbits_eq_covolume_mul_integral`
applies `IsCompatible.integral_descend_stages`. For compatible measures
and finite covolume of \(\Lambda\) in \(H\), the descended function on
\(H\backslash G\) is integrable. The product of its integral with the
covolume is the weighted count.

The measure normalization and the passage from a finite-level orbit
count to a quotient integral occur in Kottwitz, *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §16,
pp. 432–433.
