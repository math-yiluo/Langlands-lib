# Homotopy independence of corrected alignments

`innerHomotopy` proves `InnerHomotopyStatement` from `InnerComparison`. For two alignments of the same inner comparison, any two choices of correction and any two transports induced by these data give homotopic transports on the adelic class complexes.

The proof uses the common geometric isomorphism and the alignment identities. Write $k_1,k_2$ for the ambient images of the aligning elements. Their ratio $k=k_2 k_1^{-1}$ belongs to the stable subgroup by `StableModel.range_onPoints`. The two ambient identities give

$$t_R(t_2 x)=k\,t_R(t_1 x)\,k^{-1},$$

where $t_R$ embeds the target torus in the ambient group. Surjectivity of $t_1$ gives the normalizing property in `TorusResolution.stableNormalizerCorrection`. Precompose the two resulting maps with $t_1$ and the first quotient alignment $c_1$. The quotient square and `Alignment.central_iff` give the central normalization, and injectivity of $t_R$ gives the required formula for $t_2$. This proves `Alignment.toralShift_nonempty`.

`Alignment.geometricHomotopy_nonempty` uses `ToralShift.existsFactors` to obtain the locally constant last component. The six identities of `InnerHomotopyPoints` then supply a geometric homotopy. Applying `GeometricHomotopy.onClasses` to the two `Alignment.Induces` hypotheses gives the asserted homotopy of transports. Once the two alignments are given, no further use of the Galois witnesses of the inner comparison is needed.
