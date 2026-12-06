# The free rank-one comparison on local scalars

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraInhabitant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring presheaf `R₀`, `PresheafOfModules.unitOneSection` is the local section `1` of the free rank-one module presheaf. For a map `α : R₀ ⟶ R` to a ring sheaf, `unitRestrictScalarsHom_app` says that the comparison with the free rank-one `R`-module, read by restriction of scalars, acts on sections by `α`.

If `α` is locally bijective and weak sheafification of abelian groups in the common section universe inverts exactly the locally bijective maps, `sheafificationObjUnitIso_hom_unit` says that the isomorphism from the sheafified free rank-one module to the free rank-one sheaf sends the sheafification-unit image of a local scalar `r` to `α(r)`. The proof evaluates the sheafification adjunction on the comparison map. The module docstring says that the file constructs the tensor, exterior and symmetric algebras of the sheafification of a presheaf of modules, with their universal properties; that construction is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 86 declarations of the source file 3 are kept. The 83 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 14 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
