# Restriction of scalars along an isomorphism of ring sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For presheaves of rings R and S on a category and maps α : R → S and β : S → R with α ∘ β = id_S, restriction of an S-module along α and then β is naturally isomorphic to the identity (`Stacks.Sheaves.RingedPoint.presheafRestrictScalarsCompIsoId`). The comparison is the objectwise scalar restriction along the composite, identified with restriction along the identity. For sheaves on a site, `sheafRestrictScalarsCompIsoId` lifts the natural isomorphism from the underlying presheaves.

If e : R ≅ S is an isomorphism of sheaves of rings, `restrictScalarsEquivalenceOfIso` makes restriction along e⁻¹ an equivalence from R-modules to S-modules, with restriction along e as quasi-inverse. Its unit and counit are the comparisons for the two identity composites. Module sections lie in the universe of the rings. The ringed-point and stalk constructions announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 3 are kept. The 44 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
