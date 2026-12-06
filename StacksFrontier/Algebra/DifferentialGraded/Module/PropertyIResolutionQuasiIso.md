# Quasi-isomorphism of the augmentation of a DG resolution tower

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyIResolutionQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right DG module M over a DG algebra A over a commutative ring R, `DifferentialGradedModule.quasiIso_resolutionAug` proves that the tower augmentation M → I = ∏_{p≥0} Iₚ[−p] is a quasi-isomorphism on underlying cochain complexes. Here the Iₚ are those of the specified resolution tower, not arbitrary DG modules. The ring, the algebra and the modules live in one universe u.

`towerDouble` makes K^{p,q} = Jₚ^q into a double complex for a tower J (`resolutionDouble` for the resolution tower), and `towerTotalProductTotalIso` identifies the underlying complex of abelian groups of the offset-zero totalization with its product total complex. The degree-n component has coordinates Jₚ^{n−p}, and the component differential is the preceding horizontal map plus the vertical differential with sign (−1)ᵖ. The augmentation has only its p = 0 component, so it corresponds to the canonical map into the product total complex (`toProductTotal_towerTotal`).

The product-total quasi-isomorphism criterion of Tag 09J0 (`HomologicalComplex₂.quasiIso_of_isProductTotal`) applies because the augmented horizontal rows are exact (`acyclic_augment_resolution`) and remain exact upon taking degreewise opcycles, the cokernels of the incoming vertical differentials (`acyclic_opcycles_augment_resolution`). The row calculations use graded lifts and the boundary-reflecting injections in the tower. The assertion proved here concerns the augmentation, not property (I) of its target.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolutionQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
