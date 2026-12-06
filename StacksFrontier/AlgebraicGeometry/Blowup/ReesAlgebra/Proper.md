# Generation in degree one and properness of the Rees blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open U of X, `isIso_sectionRingZeroMap_reesSituation` identifies the degree-zero ring of the Rees algebra of I with Γ(U,𝒪ₓ): r times the unit corresponds to r in I⁰. `ReesAlgebraData.isGeneratedInDegreeOne` uses Iⁿ⁺¹ = I·Iⁿ, expressing a section of the next degree as a sum of homogeneous products. A finite generating set of I(U) gives finitely many degree-one generators and `finiteType_sectionRing_reesSituation` gives finite type of the section algebra over degree zero.

`isProper_blowUpToBase_of_fg` then applies properness of relative Proj when these finite-generation hypotheses hold on all affine opens. The instance `isProper_blowUpToBase` uses local Noetherianity to supply them, without assuming that X is quasi-compact.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.4.10 | `isProper_blowUpToBase` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/Proper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
