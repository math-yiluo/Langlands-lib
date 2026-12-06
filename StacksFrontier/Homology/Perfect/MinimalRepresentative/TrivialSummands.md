# Scalar extension along a localization

Module `StacksFrontier.Homology.Perfect.MinimalRepresentative.TrivialSummands`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and a submonoid T, `exists_extendScalars_iso_localizedModuleFunctor` gives a natural isomorphism between extension of scalars along R → T⁻¹R and the module localization functor `M ↦ T⁻¹M`. The component at M is the base-change equivalence `T⁻¹R ⊗_R M ≃ T⁻¹M`; naturality is checked on elements `1 ⊗ m`, which suffices by the universal property of extension of scalars. `extendScalarsTensorIso_hom_tmul`, for any R-algebra S, says that the identification of the two tensor presentations of `S ⊗_R M` sends `s ⊗ m` to `s ⊗ m`. Both lemmas are private.

The module docstring announces that bounded complexes of finite projective modules with isomorphic derived images become isomorphic after adding trivial two-term summands [stacks 0F9V]; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 2 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
