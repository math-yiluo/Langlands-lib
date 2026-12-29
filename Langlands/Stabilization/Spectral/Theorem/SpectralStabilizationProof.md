# Proof of the global spectral induction step

`spectralStabilization` proves `SpectralStabilizationStatement`, the
conditional form of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, volume II, X.8.1, pp. 1241–1243.

`Formula.Induction.difference` uses `adelicTraceReduction` with triplet
descent, the local geometric and weighted character comparisons and the
proper spectral induction. This cancels the proper spectral terms. The
geometric regrouping now identifies the sum over classes with the
difference of the discrete distributions.

If no classes remain, every geometric term vanishes by reduction.
`adelicTraceDetermination` with the full multiplier hypothesis identifies
the two coefficient functions from equality on unit tests.

In the exceptional case `ExceptionalInputs.restricted` uses the orbital
expansions instead. On every test of the specified multiplier set, all
remaining class terms vanish at some admissible level. Subtract the
semi-finite endoscopic coefficient system from the invariant one and
apply `adelicMultiplierSeparation` to the difference on this set. This
gives the comparison at each infinitesimal character on the pure products
with the local orbital condition.

`ExceptionalInputs.coefficients` fixes an irreducible index and uses its
infinitesimal character. All levels containing both the ramification set
and an initial large level are large. On each such level `propagation`
passes to the classes spanned by proper slices. Then `sharpRemoval` uses
the ordinary or twisted auxiliary calculation, the two sharp decompositions
and density at fixed compact types. We obtain equality at this infinitesimal
character on all unit tests at these levels. Fixed-character determination
gives equality of the infinitesimal parts, which agree with the original
coefficients at the chosen index.

Finally `adelicDiscreteDecomposition` identifies the trace of the endoscopic
coefficients with the transferred distribution. `adelicSpectralIdentity`
gives the equality at every pair of labels and its trace formulation. The
comparison of the two regroupings gives vanishing at every admissible
level, including those below the large levels used for determination.
