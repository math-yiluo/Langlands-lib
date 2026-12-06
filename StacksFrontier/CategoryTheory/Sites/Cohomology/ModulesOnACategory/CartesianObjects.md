# Composing derived restrictions

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`commRingOfComm`: a supplied proof of commutative multiplication induces a commutative ring structure on a ring without changing its underlying ring. `dRestrictCompIso`: for a presheaf of rings `O` and arrows `a : W ⟶ V`, `b : V ⟶ U` of `Cᵒᵖ`, the composite of the derived restrictions of scalars along `b` and then `a` is naturally isomorphic to derived restriction along `a ≫ b`. It descends the corresponding underived natural isomorphism to the derived categories, using the comparison for descent of a composite.

The module docstring announces a base-change datum, the cartesian condition and the subcategory `QC(O)`; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.CartesianObjects.IsCartesian`, `Stacks.ModulesOnACategory.CartesianObjects.baseChange`, `Stacks.ModulesOnACategory.CartesianObjects.baseChangeAdj`, `Stacks.ModulesOnACategory.CartesianObjects.canonicalBaseChangeData`, `Stacks.ModulesOnACategory.CartesianObjects.cartesianDerivedModules`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
