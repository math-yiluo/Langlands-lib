# Stability of birational morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `IsBirational.comp` proves that the composite of two birational morphisms is birational: both the generic-point bijections and the stalk isomorphisms compose.
- `IsBirational.morphismRestrict` says that a birational f : X ⟶ Y restricts to a birational morphism f⁻¹U ⟶ U for any open U ⊆ Y. The argument identifies the generic points of each open subscheme with the ambient generic points in it and compares the restricted stalk maps with the original ones.
- `isBirational_of_isIso_morphismRestrict` proves the converse if f⁻¹U ⟶ U is an isomorphism, U contains every generic point of Y, and f⁻¹U contains every generic point of X. It transports the point bijection of the isomorphism and its stalk isomorphisms back to the ambient schemes.
- `isBirational_sigmaMap` proves that the coproduct of a small family of birational morphisms is birational. The lemma `mem_genericPoints_sigmaι_iff` identifies generic-point membership in a summand with membership at its image in the coproduct. The proof then works summand by summand, using disjointness of distinct summands and the stalk isomorphisms of the open inclusions.

See also Tag 01RO.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.5.5 | `isBirational_of_isIso_morphismRestrict` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Stability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
