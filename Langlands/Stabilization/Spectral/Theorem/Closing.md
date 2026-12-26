# Closing the global induction

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.5, p. 1247, finish the geometric induction using X.5.11,
X.8.1 and independence of orbital integrals. `ClosingStatement` states
this step and the simultaneous induction for the two global identities.

A `Situation` specifies a twisted space over a number field, the adelic
spectrum, the discrete trace model, the endoscopic family and geometric
coefficient systems at the admissible levels. `Situation.Inputs` requires
the hypotheses of `SpectralStabilizationStatement` for a formula with
these same geometric data. They include the local weighted comparisons,
proper spectral induction, geometric reduction and analytic inputs described
in `SpectralStabilization`. The additional input `GeometricSide.Independent`
is independence of the orbital integrals at \(u\gamma\) on tests isolating
the given class among the remaining classes. Triplet descent is a common
hypothesis throughout.

`Situation.GlobalIdentities` conjoins the summed discrete trace identity,
the representation and trace identities at every pair of labels, and the
geometric conclusion
\[
 A^{\widetilde G,\mathcal E}(\mathcal O,V)=A^{\widetilde G}(\mathcal O,V)
\]
for every stable semisimple class at every admissible level. It also includes
equality of the individual orbital coefficients on the remaining locus.

The simultaneous induction is quantified over any family of situations
over the field. Its premise supplies the inputs for each member assuming
both global results for members of strictly smaller dimension. Dimension
is the relative dimension of the smooth group in `AdelicTwist`. Taking
the family of all realized spaces gives the global induction subject to
this premise. The local theorems and construction of the realizations are
external to the induction. For any geometric system covered at the given
level, meaning that every occurrence is realized by a family member,
the conclusion supplies `GeometricCoefficients.System.VI54Statement`
and hence `ExceptionalVI54Statement` for every parameter presentation
of that system.
