# Matching singular loci along ordinary and normalized blowup chains

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.SingularBlowupChainMatch`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SingularLociMatch` gives two schemes over a common base an open scheme immersing into both, with both singular loci contained in its images. Thus corresponding singular points have the same local rings over the base. Matching is preserved when both sides are blown up at the corresponding closed point in the common open. If a blowup only takes place at a regular point and the fibre introduced there is regular, it does not change the singular locus being matched.

For a two-dimensional local normal Nagata domain defining a rational singularity, `exists_singularPointBlowupChain_of_normalizedBlowUpChain` takes a supplied normalized point-blowup chain. It proves normality and the dimension-two condition at closed points of its final scheme, and constructs a chain of ordinary blowups at singular closed points with normal stages and matching final singular loci. The inductive step uses normality of the ordinary blowup at a rational singularity and regularity over regular centres. The matching also transports stalkwise principal generation of a pulled-back base ideal from one scheme to singular stalks of the other. This is a comparison with a supplied chain, not a regularity or termination theorem for the ordinary chain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/SingularBlowupChainMatch.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
