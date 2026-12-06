# Pure tensors and extensionality for the DG bimodule tensor functor

Module `StacksFrontier.Algebra.DGA.BimoduleTensorExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG bimodule `N` between differential graded algebras `A` and `B` over a commutative ring and a right DG `A`-module `M`, `tensorObj` names the resulting right DG `B`-module M ⊗ₐ N, and `tensorPure` names its universal balanced bilinear map. The construction uses a common universe for the base ring, algebras and carriers.

`BalancedBilinearMap.postcomp` composes a balanced bilinear map with a DG homomorphism on its target. Thus `tensorObj_hom_ext` follows from uniqueness for the tensor product: two maps to any right DG `B`-module agreeing on all pure tensors are lifts of the same balanced bilinear map. `tensorCompFunctor_map_pure` sends x ⊗ y to g(x) ⊗ y under the tensor of a DG map g with the identity on `N`.

The module docstring also announces commutation of M ↦ M ⊗ₐ N with the shift, the comparison of cone triangles and exactness on homotopy categories; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/BimoduleTensorExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 5 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
