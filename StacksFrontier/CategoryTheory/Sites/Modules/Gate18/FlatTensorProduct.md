# Tensor products of flat module sheaves

Module `StacksFrontier.CategoryTheory.Sites.Modules.Gate18.FlatTensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

With the stated weak sheafification and local bijectivity in the ring and module universes, the tensor product G ⊗ F of flat module sheaves G and F is flat (`isFlat_tensor`); flatness of F means that tensoring on the right with F is exact. Tensoring successively on the right by G and F is exact, since finite-limit and finite-colimit preservation compose. A natural associativity isomorphism identifies that composite with tensoring on the right by G ⊗ F. The proof builds this association from the objectwise tensor isomorphism and comparisons that become isomorphisms after sheafification, so exactness transports to the latter functor.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G6Q](https://stacks.math.columbia.edu/tag/0G6Q) | `isFlat_tensor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Gate18/FlatTensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
