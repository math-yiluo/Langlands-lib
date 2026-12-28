# Extending relative chamber traces to the full local spectrum

Arthur, *A Stable Trace Formula I*, §3, p. 39, uses a full twist integral
for the local weighted character. The comparison on pp. 48–49 uses
twists relative to an ambient Levi. `OutsideData.LocalSpectrum` gives
a construction relating these two integrals for a product extension
of the test function in height coordinates.

Fix a height pairing and write \(z\) for the central height space.
The data include ordinary trace measures and traceability, the set of
coordinates used for the invariant image, and a Haar measure on each
full twist group. Its chart identifies this measure with Euclidean
volume on \(\mathfrak a_M\cap z^\perp\) and realizes the twists by
the exponential of the height pairing. Relative axes have the same
volume normalization. For every proper pair \(K<N\), representation
\(\pi\) of the local height domain of \(K\), and relative twist
\(\psi\), one supplies `LocalChambers`. The trace
\(T(\psi,f)\) of its weighted operator at scalar one must be integrable
in \(\psi\) for each level test \(f\).

`join` uses the orthogonal decomposition into the relative axis of
\(K\) over \(N\) and the full axis of \(N\). `preserving` follows from
the volume formula for orthogonal addition and the chart normalizations.
For a smooth bump \(b_N\) equal to one near zero, `op` uses the relative
chamber weight and multiplies the integrated action by the inverse
Fourier transform of \(b_N\) at the chart of the ambient twist \(\tau\).
The trace in these coordinates is
\[
  T(\psi,f)\,(\mathcal F^{-1}b_N)(\mathrm{chart}_N(\tau)).
\]
`integrable` applies product integrability to these factors and transports
the result to the full axis of \(K\). This provides `operators` and their
compatible `full` coordinates.

By `LocalChambers.integral_trace` the ambient integral is \(T(\psi,f)\)
for every relative twist. `weighted` applies the full-axis Fubini formula
to obtain the relative integral. `weighted_independent` follows for all
pairs, using the ordinary trace on the diagonal. The construction leaves
the choice of the relative chamber families, their integrability, and
their identification with the inducing representations to applications.
