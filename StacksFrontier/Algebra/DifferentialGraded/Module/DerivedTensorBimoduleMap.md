# A bimodule map induces a derived tensor transformation

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : N → N′ of differential graded (A, B)-bimodules over a commutative ring, all in one universe, `DifferentialGraded.Bimodule.tensorHomOfBimoduleHom` sends m ⊗ n to m ⊗ f(n). The balanced tensor universal property produces the homomorphism and checks its identity and composition laws on pure tensors. Naturality in the right A-module gives `tensorModuleNatTrans`, functorial in f (`tensorModuleNatTrans_id`, `tensorModuleNatTrans_comp`); this descends to the homotopy categories (`tensorHomotopyNatTrans`) and then the target is localized (`ordinaryTensorNatTrans`).

The universal property of the total left derived functor gives `derivedTensorNatTrans`, from derived tensoring with N to derived tensoring with N′. By `derivedTensorNatTrans_app_comp_counit`, at the image of an object X of K(A) this map followed by the derived-to-ordinary comparison for N′ equals the comparison for N followed by the ordinary map at X. The file does not show that the transformation is invertible when f is a quasi-isomorphism. The module docstring also lists functoriality of the derived transformation in f and a reduction of that invertibility to modules with property (P); they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09S3](https://stacks.math.columbia.edu/tag/09S3) | `derivedTensorNatTrans` | the natural transformation 1 (x) f |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBimoduleMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 16 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
