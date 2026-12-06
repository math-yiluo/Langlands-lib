# Right differential graded modules and their morphisms

Module `StacksFrontier.Algebra.DGA.Abelian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, `DifferentialGradedAlgebra` is a ℤ-graded associative `R`-algebra with a square-zero `R`-linear differential of degree +1. The signed Leibniz rule on homogeneous elements uses the sign (−1)ⁿ of the degree n of the first factor. The algebra is not assumed commutative.

`DifferentialGradedModule` is a right module over such an algebra, with a compatible `R`-module structure, a grading that is an internal direct sum, and a square-zero differential of degree +1. Right multiplication adds degrees and the Leibniz rule uses the sign of the degree of the module element. The right action is encoded by a left action of the opposite algebra. The base, algebra and carriers have independent universes.

## Main definitions and results

`DifferentialGradedModule.Hom` bundles an `R`-linear map preserving the right action and each degree and commuting with the differentials. Identities and composition (`Hom.id`, `Hom.comp`) are those of the underlying linear maps, and make the modules with carriers in one universe a category. That category is preadditive (`instPreadditive`): zero, addition and negatives are taken on the underlying linear maps, and linearity of composition proves bilinearity.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 2.1 | `DifferentialGradedAlgebra` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/Abelian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
