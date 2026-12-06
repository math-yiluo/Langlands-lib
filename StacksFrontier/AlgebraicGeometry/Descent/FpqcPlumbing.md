# Stability properties of flat surjective morphisms

Module `StacksFrontier.AlgebraicGeometry.Descent.FpqcPlumbing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file states, as lemmas rather than instances, facts about morphism properties of schemes that Mathlib has but that instance search does not find. `flat_isZariskiLocalAtSource` gives locality at the source for flatness, from the ring-homomorphism criterion. Surjective flat morphisms are stable under base change and composition (`isStableUnderBaseChange_surjective_inf_flat`, `isStableUnderComposition_surjective_inf_flat`), and surjective flat quasi-compact morphisms under base change (`isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact`); each follows from the stability of the factors of the infimum. `isLocalIso_inf_surjective_le_surjective_inf_flat`: a surjective local isomorphism is surjective and flat, by source-locality of flatness and the flatness of identities.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 8.5.5 | `flat_isZariskiLocalAtSource` | special case |
| EGA | I 6.6.4 | `isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/FpqcPlumbing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
