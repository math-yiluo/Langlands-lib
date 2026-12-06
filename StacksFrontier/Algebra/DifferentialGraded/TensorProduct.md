# The tensor product of differential graded algebras

Module `StacksFrontier.Algebra.DifferentialGraded.TensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring, the tensor product of two differential graded algebras (the library's `DifferentialGradedAlgebra`) uses Mathlib’s graded tensor multiplication (`GradedTensorProduct`), with Koszul sign when the inner two homogeneous factors are exchanged. The grading `tensorProductGrading` is total degree: the homogeneous tensors of bidegrees (p,q) with p+q=n span the degree-n piece, and `tmul_mem_grading` records that such a tensor has degree p+q. The decomposition is obtained by grouping the direct sum over bidegrees according to their totals (`totalEquiv`, `gradingEquiv`).

The tensor differential `tensorProductDifferential` sends a ⊗ b, for a of degree p, to d a ⊗ b + (−1)ᵖ a ⊗ d b (`tensorProductDifferential_tmul`). The proof reduces the differential square and the Leibniz rule to homogeneous tensors, where the mixed terms cancel and the multiplication signs give the graded Leibniz identity. The structure `TensorProductData` lists the axioms for this grading and differential; `gradedTensorProduct` verifies them, and `DifferentialGradedAlgebra.tensorProduct` is the resulting differential graded algebra.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `tensorProductGrading` | the total grading |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `tensorProductDifferential` | the signed differential |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `gradedTensorProduct` | the differential graded algebra construction |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `tensorProduct` | the coefficient differential graded algebra |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `tmul_mem_grading` | the degree of a pure tensor |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `tensorProductDifferential_tmul` | the homogeneous differential formula |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `GradedTensorProduct` | the Koszul-signed underlying algebra |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `GradedTensorProduct.of` | the underlying module identification |
| [065W](https://stacks.math.columbia.edu/tag/065W) | `GradedTensorProduct.tmul_coe_mul_coe_tmul` | the homogeneous multiplication formula |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `tensorProductDifferential` | (i) |
| SGA | 4 XVII 1.1.10 | `tensorProduct` | (i) |
| SGA | 7 XII 1.9 | `GradedTensorProduct` |  |
| SGA | 7 XII 1.9 | `GradedTensorProduct.tmul_coe_mul_coe_tmul` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/TensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
