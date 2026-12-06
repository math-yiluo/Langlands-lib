# Restriction of scalars for right DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG R-algebras A and B over a commutative ring R, `DifferentialGradedAlgebra.Hom` is an R-algebra map φ : A → B preserving degrees and commuting with the differential. For a right DG B-module N, `DifferentialGradedModule.restrictScalars` keeps its carrier, grading and differential and sets x ⋅ a := x ⋅ φ(a). The grading law follows because φ preserves degrees, and the Leibniz rule follows by replacing φ(d_A(a)) with d_B(φ(a)). The construction is restriction on modules, not a derived functor.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `restrictScalars` | restriction_notation |
| [061V](https://stacks.math.columbia.edu/tag/061V) | `DifferentialGradedAlgebra` | differential graded algebras |
| [061X](https://stacks.math.columbia.edu/tag/061X) | `DifferentialGradedAlgebra.Hom` | homomorphisms of differential graded algebras |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.6 | `restrictScalars` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
