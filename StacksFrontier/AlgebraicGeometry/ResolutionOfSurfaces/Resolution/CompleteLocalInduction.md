# Fraction-field degree induction for complete local domains

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A domain finite over a Noetherian complete local ring is again a Noetherian complete local ring (`isNoetherianCompleteLocalRing_of_finite`). For a faithful extension R → A of domains, an intermediate field M of the fraction fields gives the subalgebra `intermediateSubalgebra R A M`, that is A ∩ M. When A is integrally closed and integral over R, M is the fraction field of A ∩ M (`isFractionRing_intermediateSubalgebra`) and A ∩ M is integrally closed (`isIntegrallyClosed_intermediateSubalgebra`). If moreover A is finite over R and M is neither end of the extension, the tower formula for module finranks over the domains makes both degrees strictly smaller than the rank of A over R (`finrank_intermediateSubalgebra_lt`).

The theorem `exists_isResolution_of_steps` concludes that the spectrum of every Noetherian complete local normal domain of dimension two has a resolution, from two hypotheses: a base case for such a domain finite over a regular complete local ring of dimension two whose fraction field extension has no intermediate field other than its ends, and an inductive step: for a finite injective map B → A of such domains, with A of dimension two, a resolution of Spec B together with resolutions for all such domains finite of degree at most [A : B] over a regular complete local ring of dimension two give a resolution of Spec A. The proof writes the domain as finite over a power series ring by Cohen's structure theorem and argues by strong induction on the finrank. It is an induction principle for obtaining resolutions, not a proof of the geometric step itself. The module docstring names a second degree lemma that is not in the file; both bounds are in `finrank_intermediateSubalgebra_lt`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteLocalInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
