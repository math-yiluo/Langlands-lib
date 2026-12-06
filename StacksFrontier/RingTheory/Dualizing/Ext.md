# Maps from an annihilated object to a local object

Module `StacksFrontier.RingTheory.Dualizing.Ext`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.PowerTorsionBaseChange.hom_eq_zero_of_isLocal`: in a category with zero morphisms, let `F` be an endofunctor with a natural transformation `η : 𝟭 ⟶ F`. If `F(T)` is zero and `η_Z` is an isomorphism, then every morphism `g : T ⟶ Z` is zero. By naturality `g ≫ η_Z = η_T ≫ F(g)`, which factors through the zero object `F(T)`; cancelling the isomorphism `η_Z` gives `g = 0`.

The file also re-exports into the namespace `Dualizing.PowerTorsionBaseChange` four declarations of `Dualizing.Coreflection`: `complexUnit`, `derivedUnit`, `derivedUnit_app_Q` and `isIso_app_of_iso`.

The module docstring announces that Ext out of an `I`-power-torsion module is unchanged by flat base change along `A → B` with `A/I ≅ B/IB`, together with the localization functors and the coreflection used to prove it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Ext.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 1 are kept. The 54 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
