# Cuspidal traces of convolutions with a single rational orbit

`GeneralLinearSingleOrbitCuspidalTraceStatement` gives the ordinary trace of
an integrated convolution on the full cuspidal Hilbert space. The hypotheses
are the two Hilbert–Schmidt actions, vanishing radical integrals for the
second factor, elliptic support at a finite place, and isolation of one
rational conjugacy class for the positive-torus average. The trace equals the
selected geometric term for every package of compatible geometric measures.
The rational centralizer covolume is finite when the orbital value is
nonzero.

`GeneralLinearSingleOrbitCuspidalTwistedTraceStatement` gives the corresponding
trace for the Weil restriction in a cyclic extension. It uses ellipticity
of the local norm and isolation of one rational twisted conjugacy class.
The trace is the trace on the full cuspidal Hilbert space of the compression
of the quotient convolution composed with the standard twist. The
positive-torus average, compatible measures and conditional finiteness
are the twisted counterparts of the ordinary quantities.

The proofs apply `generalLinearSingleOrbitTrace` and
`generalLinearSingleOrbitTwistedTrace` with the proved simple trace formulas.
The second convolution factor places the image of the convolution in the
cuspidal subspace. `cuspidalIntegratedTraceOfConvolution` identifies the
ordinary integrated trace with the ambient trace, and
`cuspidalCompressionTraceOfConvolution` identifies the twisted compression
trace with the ambient twisted trace. The single-orbit formula then supplies
the geometric term and the covolume assertion. In the twisted case the
choices of proofs of quotient invariance and integrability give the same
operator by proof irrelevance.
