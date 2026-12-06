# Property-(P) resolutions of DG bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimodulePropertyP`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DifferentialGraded.Bimodule.exists_propertyP_resolution` proves that a DG (A,B)-bimodule M over a commutative ring admits a DG bimodule homomorphism P ⟶ M that is a quasi-isomorphism on the underlying right B-module cochain complexes. The base ring, algebras and carriers use the same universe. Property (P) is expressed as existence of a `DifferentialGradedModule.PropertyPFiltration` on the right DG module `toTensorModule A B P` corresponding to P over the graded tensor algebra Aᵒᵖ ⊗_R B.

The proof applies the module resolution theorem over that tensor algebra and then transfers the resolving module back to a bimodule. It transports the filtration through the comparison isomorphism, composing the stage embeddings with the isomorphism and leaving the stages and quotient data unchanged. The tensor-algebra homomorphism descends to a bimodule homomorphism by full faithfulness; the quasi-isomorphism condition transfers via its cycle-and-boundary description, which uses the underlying grading and differential.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQK](https://stacks.math.columbia.edu/tag/0FQK) | `exists_propertyP_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimodulePropertyP.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
