# Čech vanishing on a finite standard affine cover

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Cech.StandardCoverVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be a quasi-coherent module, `U` an affine open of its scheme, and `gᵢ` a finite family of sections of `𝒪_X` on `U`. If the `gᵢ` generate the unit ideal, `exactAt_cechComplex` proves exactness in every positive degree for the Čech complex of the corresponding basic opens. If the basic opens of the `gᵢ` cover `Spec Γ(X,U)`, they generate the unit ideal, and `isZero_cechCohomology_of_isStandardOpenCover` gives zero positive-degree Čech cohomology.

An intersection indexed by a tuple is the basic open of the product of its entries. By quasi-coherence, sections on that intersection are the localization of `Γ(F,U)` at the product. The maps `toCechTerm` and `ofCechTerm` are mutually inverse in each degree, and `d_comp_toCechTerm` identifies the alternating restriction differential with the algebraic Čech differential. Algebraic exactness supplies a primitive that can be transported back. The comparison uses only these degreewise maps; the module docstring also lists a bundled degreewise isomorphism among its definitions, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01X9](https://stacks.math.columbia.edu/tag/01X9) | `isZero_cechCohomology_of_isStandardOpenCover` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.2.4 | `exactAt_cechComplex` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Cech/StandardCoverVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 27 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Cech.cechTermIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
