# The DG tensor–Hom adjunction and comparison of Hom complexes

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a DG (A,B)-bimodule N over a commutative ring R. For a right DG A-module M and a right DG B-module P, a map M ⊗_A N ⟶ P can be read as a map M ⟶ Hom•_B(N, P). The internal Hom here is the right DG A-module obtained from the left action on N.

## Main definitions and results

- `DifferentialGraded.Bimodule.tensorCompFunctor_adj_homModuleFunctor` is the adjunction on categories of DG modules, whose morphisms are the closed degree-zero maps. Currying a map g sends homogeneous x to y ↦ g(x ⊗ y). The grading, balance and differential of pure tensors give the laws for this map into the internal Hom. Conversely, evaluation is a balanced bilinear pairing that lifts through the tensor product. This direction is also recorded by `exists_tensorHomLift`, with its value on pure tensors having homogeneous first factor.
- `tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor` descends the adjunction along the homotopy quotients using the compatibility isomorphisms for the tensor and internal Hom functors.
- `exists_tensorHomComplexIso` gives, in each integer degree n, an R-linear equivalence of the two spaces of homogeneous maps. It has the same evaluation formula on pure tensors with homogeneous first factor and commutes with the Hom differentials, so it expresses an isomorphism of Hom complexes. For the inverse, tensor the homogeneous map with N and follow by the closed evaluation map. Linear extensionality on pure tensors proves the inverses, and the signed differential formula proves compatibility.

The all-degrees theorem does not assume a graded universal property of the tensor product. The file does not construct an adjunction on derived categories. The docstrings refer to a public degree-zero bijection; in this file that bijection is private and is reached through the adjunction.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LN](https://stacks.math.columbia.edu/tag/09LN) | `tensorCompFunctor_adj_homModuleFunctor` | the differential graded case in degree zero |
| [09LN](https://stacks.math.columbia.edu/tag/09LN) | `tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor` | the differential graded case in degree zero, on the homotopy categories |
| [09LN](https://stacks.math.columbia.edu/tag/09LN) | `exists_tensorHomComplexIso` | the differential graded case in every degree, as an isomorphism of Hom complexes |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.2 | `tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 54 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.pureHomogeneous_apply`, `DifferentialGraded.Bimodule.tensorHomEquiv`, `DifferentialGraded.Bimodule.tensorHomEquiv_symm_pure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
