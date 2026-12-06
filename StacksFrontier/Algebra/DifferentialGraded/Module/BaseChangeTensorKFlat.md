# The degree sign and bilinear right action of a differential graded module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeTensorKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `M` be a right differential graded module over a differential graded algebra `B` over a commutative ring `R`, in the common universe. The map `DifferentialGradedModule.absKoszulSign` assembles multiplication by `(−1)^p` on each degree-`p` summand through the graded direct-sum decomposition. The formula on a homogeneous element is `absKoszulSign_apply_coe`.

The map `rightActionBilinear` packages `(x,b) ↦ x · b` as an `R`-bilinear map. The scalar-tower identity and commutation of base scalars with the right action prove linearity, and `rightActionBilinear_apply` identifies the value with the action of the opposite ring. The module docstring also describes a K-flat derived tensor comparison, which is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 78 declarations of the source file 4 are kept. The 74 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
