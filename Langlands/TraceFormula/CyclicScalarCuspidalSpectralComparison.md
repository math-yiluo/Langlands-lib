# Cuspidal spectral sums for the matched scalar quotients

`CyclicScalarCuspidalSpectra` fixes one Hilbert decomposition of each full cuspidal space before test functions are chosen. The ordinary decomposition follows from compactness of cuspidal convolutions. The Weil decomposition and cuspidal multiplicity one identify the adelic twist with a permutation of the upper summands. The scalar torus is fixed by the twist, which preserves the quotient Haar measure.

`cyclicScalarCuspidalSpectralComparison` takes a fixed matched archimedean convolution pair and applies the uniform geometric comparison at every enlarged finite level. The two geometric trace inputs give trace-class operators with cuspidal range and one positive scalar relating their traces. Compressing to the cuspidal spaces preserves the traces. The ordinary Hilbert sum gives the sum of the lower compressions. The upper permutation gives the sum of twisted compressions over its fixed summands. Both formulas use the same scalar at every enlarged level for the prescribed normalized finite measures.

The result gives the spectral sums before inserting the local factorization and separating the character fibres. It assumes global matching and the simple base-place comparison, following the comparison of the simple trace formulas in Arthur–Clozel, Chapter 1, §6.3, and Henniart–Lemaire, II.6.3–6.13.
