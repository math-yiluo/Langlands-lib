# Independence of the degree-one index from the torus resolution

`resolutionIndex` proves `ResolutionIndexStatement` from `EllipticIndexInputs`.
Let \(G\) be connected reductive over a number field \(F\), let \(\theta\)
be an automorphism and let \(p\) be a quasi-semisimple rational point.
For the stable centralizer inclusion \(I\to G\) of \(p\), write \(j_R\)
for the map
\[
 H^1_{\mathrm{ab}}(\mathbb A_F/F,I)
 \longrightarrow H^1_{\mathrm{ab}}(\mathbb A_F/F,G)
\]
computed in a torus resolution \(R\). The index \(R.d\) is the order
of its cokernel.

The proof applies `resolutionIndex_of_relativeLift` from `RelativeShift`
to `relativeLift` from `RelativeLiftProof`. For any two resolutions
\(R,S\), the latter aligns the tori over \(\overline F\) and corrects
the resulting maps on adelic classes for the Galois action. The resulting
relative lift gives transports of both shifted complexes used to compute
the degree-one groups. The two ways of transporting a cocycle along the
square with \(j_R\) and \(j_S\) differ by a boundary, so the square
commutes on cohomology.

Both vertical maps are bijective. The ambient isomorphism therefore
carries the image of \(j_R\) onto the image of \(j_S\).
`TorusResolution.ShiftedComparison.cokernelEquiv` gives the induced
equivalence of quotients. Taking `Nat.card` yields \(R.d=S.d\)
without requiring a separate finiteness hypothesis.
