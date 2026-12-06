# Endomorphism differential graded algebras of cochain complexes

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex M of modules over a commutative ring R, the modules in the universe of R, `CochainComplex.endomorphismDGA` identifies the degree-n endomorphisms with degree-n cochains M → M. The unit is the identity cochain, multiplication is graded composition, and d(f) = d_M ∘ f − (−1)ⁿ f ∘ d_M. The construction specializes the DG Hom representation to M; its unit, multiplication, and differential formulas give the required identities.

`DifferentialGradedAlgebra.leftActionEquivHom` identifies, for a DG algebra A over R, a left action of A on M specified by cochains with a DG algebra homomorphism A → End(M), sending each homogeneous a to its action cochain. The two conversions are inverse by extensionality on homogeneous pieces. This is the cochain-action presentation, not a separate classification of all bundled module structures.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQ3](https://stacks.math.columbia.edu/tag/0FQ3) | `endomorphismDGA` | endomorphism algebra |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
