# Transport of measured local orbital matching

`centralizerTransport` identifies the centralizers of matching points
through their matrix coordinates and the common centralizer in the target.
The induced equivalences on left quotients preserve the quotient integration
formulas when the ambient and centralizer measures are pushed forward.

`orbitalIntegral_comp_eq_of_weightedTransferMatchAt` transports a local
matching relation in matrix coordinates to the corresponding group-point
coordinates, assuming `ω ∘ Q` is trivial on the centralizer of `δY`. The
measured transfer hypothesis applies with the transported source centralizer
Haar measure on the target. The quotient integral changes variables by the
induced homeomorphism. Under the same character-triviality hypothesis,
`orbitalIntegral_comp_eq_orbitWeight` expresses the weighted side as an
ordinary orbital integral using `orbitWeight` and the integral of a
constant multiple.

This is the change of coordinates for the local matching of
Henniart–Herb, §7.5, with compatible quotient measures explicit.
