# The geometric trace expansion on a compact canonical automorphic quotient

`canonicalCompactTraceExpansion` gives trace class and the ordinary
geometric expansion for every smooth compactly supported adelic test on a
connected reductive affine group over a number field with compact
norm-one rational quotient.

Dixmier–Malliavin writes a smooth compactly supported adelic test as a
finite sum of convolutions of compactly supported continuous functions.
On the compact positive quotient, `groupSchemeCompactQuotientL2TraceClass`
applies `compactQuotientConvolutionTraceClass` to each convolution, using
the original Haar-compatible quotient and regular action. The action is
additive in the weight, so the operator for the original test is trace
class. `splitComponentL2Equiv` intertwines the positive and canonical
actions, and trace cyclicity transfers the trace and trace-class
property to the canonical action.

`positiveQuotientTraceComparison` equates the trace with the trace of the
average's action on the norm-one quotient and shows that the average is
continuous with compact support. `intrinsicPositiveHaarMeasure_eq`
identifies the normalizing measure in `canonicalNormOneAverage`. For the identity
automorphism, `integrable_twistedKernelDiagonal_and_operatorTrace_eq`
gives the trace as the integral of the ordinary kernel diagonal.
The lemmas in `CompactRationalTraceGeometry` give a finite family
representing exactly the contributing rational classes and show that
their rational centralizer quotients are compact. Compatible measures on
these quotients are regular and hence have finite total mass.
`hasSum_twistedOrbitalIntegral_of_isCompatible` unfolds the diagonal
and gives `SimpleTraceGeometricExpansion` for every compatible family
of centralizer and quotient measures.

The convolution step uses the last paragraph of the proof of Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), Lemma 9.3.3,
printed pp. 247–248 (PDF pp. 259–260), registered as
`getz-hahn-2024-automorphic-representations` with SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
The same source discusses the compatible measures in §18.4, after
Corollary 18.4.1, printed p. 485 (PDF p. 492). The compact-quotient
diagonal and its unfolding follow Arthur, *An introduction to the trace
formula* (2005), §1, (1.1)–(1.4), printed pp. 8–9 (PDF pp. 20–21), in
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` with SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
