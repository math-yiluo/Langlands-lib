# Transport of the affine derived quasi-coherent comparison

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineComparisonTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedQuasicoherentComparison_isEquivalence_of_schemeIso` proves that the comparison from the derived category of quasi-coherent modules to the subcategory of the derived category with quasi-coherent cohomology is an equivalence on `X` whenever it is one on an isomorphic scheme `Y`. Restriction along the scheme isomorphism and its inverse (`modulesRestrictAlong`, defined for open immersions) gives an additive equivalence of module categories preserving finite limits and colimits, `modulesRestrictionEquivalence`. It respects quasi-coherence; `liftObjectPropertyEquivalence` restricts such an equivalence to the corresponding full subcategories. After deriving, the natural homology comparison likewise identifies the subcategories defined by quasi-coherent cohomology. The comparison functors commute with these equivalences.

`derivedQuasicoherentComparison_isEquivalence_of_isAffine` applies the result to the canonical isomorphism from an affine scheme to the spectrum of its ring of global sections, where the affine comparison is an equivalence by the spectrum result. The derived categories are the locally small models.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineComparisonTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
