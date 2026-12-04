# Spectral sums for adelic tests with Hecke-corner factors

`hasSum_restrictedSpectralWeights` uses the local factors of
`RestrictedTraceSummand` in `hasSum_trace_restrictedAdelicTest_corner`. It
collects the traces at the fixed set of places and at infinity into a
coefficient independent of the added Hecke-corner tests.

`hasSum_restrictedSpectralWeights_full` obtains the initial sum of compressed
traces from the Hilbert sum trace formula. The discrete variant uses
`hilbertSum_trace_hasSum_comap` to identify the ambient compression to each
summand with its compression inside the discrete spectrum.

`hasSum_restrictedSpectralWeights_of_range` applies the same expansion to the
Hilbert decomposition of a closed subspace containing the range of the full
integrated action. The full action supplies trace class. Compression to the
subspace preserves the trace by `compression_trace_of_range`, and the traces
of its summands are computed as ambient compressions.
