# Flat generators for sheaves of modules

Module `StacksFrontier.CategoryTheory.Sites.Modules.FlatTensorShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a small site (all universes equal to `u`) with weak sheafification and `J.WEqualsLocallyBijective` for abelian groups, and `R` a sheaf of commutative rings. `isFlat_extensionByZero_unit` proves that the extension by zero `j_{U!}O_U` of the structure sheaf on the slice over any object `U` is a flat `R`-module: it is isomorphic to the sheafification of the free Yoneda presheaf of modules on `U`, which is flat, and sheafification preserves flatness. `exists_epi_from_flat` gives, for every sheaf of `R`-modules `M`, a flat `P` with an epimorphism `P ⟶ M`, namely the coproduct of such extensions by zero over the generators of `M`, flat because flatness is closed under coproducts. `mono_comp'` and `mono_of_fac` are monomorphism lemmas with explicit arguments.

The module docstring announces that tensoring a short exact sequence with flat third term keeps it short exact (Tag 03EX); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/FlatTensorShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 4 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
