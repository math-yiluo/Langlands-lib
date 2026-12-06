# The chosen internal Hom presentation for a bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, in the same universe as the modules. For a differential graded (A, B)-bimodule X and a right differential graded B-module P, `DifferentialGraded.Bimodule.homPresentation` X P abbreviates the chosen internal Hom presentation of Hom^•_B(X, P) for the underlying right B-module of X with its given left A-action. It simply applies `DifferentialGradedModule.homModulePresentation`, the value of the internal Hom functor of Tag 0FQQ, to that pair of data. The module docstring also describes precomposition with a bimodule homomorphism as a natural transformation of internal Hom functors, with its functoriality; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomPrecompositionFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
