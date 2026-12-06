# Evaluation for internal Hom out of the structure sheaf complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCompositionUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two lemmas on local sections over a ringed site. `structureSheafComplex_section_eq_zero`: the structure sheaf complex `O[0]` is concentrated in degree zero, so every section of it over an object `U` in a degree `r ≠ 0` is zero. `applyHomSection_structureSheafHomIso_inv`: for a complex `W`, applying the inverse of the identification `structureSheafHomIso X W : SheafHom(O[0], W) ≅ W` to a degree-`n` section `w` over `U` and evaluating the result at the unit section `structureSheafOne X U` returns `w`; it follows from `inv_hom_id`.

The module docstring announces a unit law for the composition morphism of internal Hom complexes and of derived internal Homs, the collapse of a total tensor complex against `O[0]`, and invertibility results for the base case of Stacks 08JJ; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 2 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
