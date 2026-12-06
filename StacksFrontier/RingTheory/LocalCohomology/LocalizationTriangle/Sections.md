# The base ring acts on sections over the open complement

Module `StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring, `I` an ideal and `U = Spec A ∖ V(I)` with open immersion `ι : U ⟶ Spec A`. `complementTopScalars` is the structure map `A → Γ(U, ⊤)`. `appIsoScalars` is the ring map `Γ(U, ⊤) → Γ(Spec A, ι ''ᵁ ⊤)` given by the open-immersion isomorphism, and `imageTopScalars` is the composite `A → Γ(Spec A, ι ''ᵁ ⊤)`. `appIsoScalars_eq_id` shows that `appIsoScalars` is the identity, so `imageTopScalars_eq` gives `imageTopScalars I = complementTopScalars I`. The module docstring announces a natural isomorphism between two descriptions of the sections of a sheaf of modules on `U`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 5 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
