# The Laurent algebra of an invertible scheme module

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf L on a scheme T, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurent` is the `ℤ`-graded algebra sheaf `⨁ₙ L⊗ⁿ` (n ∈ ℤ) of all its integral tensor powers (the library's `laurentAlgebra`), built with the sheaf condition on the structure presheaf, `isSheafStruct`. `ringedSpaceHom` is the morphism of ringed spaces underlying a morphism of schemes.

The module docstring announces the module `ℳ̃_T` that Tag 01O6 attaches to a quadruple, with the action of graded algebras on graded modules, the balancing relations and its universal property; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 3 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
