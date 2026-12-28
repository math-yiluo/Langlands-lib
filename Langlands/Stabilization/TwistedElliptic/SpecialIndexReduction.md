# Inputs for trivial transport by the stable centralizer

`SpecialIndexReductionStatement` is an internal reduction of
[`SpecialIndexStatement`](SpecialIndex.md) to three assertions about
comparisons of torus resolutions.

* [`InnerCorrectionStatement`](InnerComparison.md) gives a correction
  for every alignment of an inner comparison.
* [`TorusResolution.InducedTransportStatement`](InducedTransport.md)
  gives an induced transport for every corrected alignment.
* [`InnerHomotopyStatement`](InnerComparison.md) compares any two such
  transports for the same inner comparison by a homotopy.

The choice of inputs comes from the second clause of `SpecialIndexStatement`.
For \(t\in I_q\), conjugation sends \(g\) to \(t^{-1}gt\). A lift of \(t\)
to the geometric points of the stable model compensates for this conjugation
in the ambient equation of an [alignment](RationalTransport.md). Thus the
identity maps of the four tori give a distinguished alignment. Its trivial
correction induces the identity transport, so comparison with it by homotopy
is enough to identify the map on degree-zero classes. The identity already
has the required topology.

The conclusion includes all four clauses, with finiteness and both
component bijections formulated on the descended cosets. These three
clauses concern geometric points and their cochains and require no
comparison of torus resolutions.
