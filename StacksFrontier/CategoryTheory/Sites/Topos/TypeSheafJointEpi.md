# Joint local surjectivity implies an epimorphic coproduct map

Module `StacksFrontier.CategoryTheory.Sites.Topos.TypeSheafJointEpi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (C, J) admit sheafification of presheaves valued in `Type t`, and let ψᵢ : Aᵢ → B be a family of maps of sheaves of types such that the Aᵢ have a coproduct. `epi_sigmaDesc_of_forall_exists_covering` assumes that each section b ∈ B(X) lies, after restriction along each arrow of some covering sieve, in the image of one of the ψᵢ. It proves that ∐ᵢ Aᵢ → B is epic. Each local lift maps into the coproduct via its summand inclusion, so the image sieve of the coproduct arrow contains the covering sieve. The index i may vary from one arrow to another.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 4.4.3 | `epi_sigmaDesc_of_forall_exists_covering` | (iii) ⇒ (i) |
| SGA | 3 VIB 10.15 | `epi_sigmaDesc_of_forall_exists_covering` | partial |
| SGA | 3 VIIA 8.1.4 | `epi_sigmaDesc_of_forall_exists_covering` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Topos/TypeSheafJointEpi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
