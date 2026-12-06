# The representable right differential graded module

Module `StacksFrontier.CategoryTheory.DifferentialGraded.Representable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects `x` and `y` of a differential graded category `A` over a commutative ring `R`, `representableModule A x y` is a right differential graded module over the endomorphism algebra `endAlgebra A x`, with underlying module `repTotal A x y`, the direct sum `⨁ n, A.Hom x y n` (`representableModule_M`), and the tautological grading (`representableModule_grading`). A homogeneous endomorphism `a` of degree `i` acts on a homogeneous `b` of degree `n` by precomposition, giving `A.comp rfl b a` in degree `n + i` (`repActionLinear_of`); `repActionLinear` extends this linearly, and `repModule` is the resulting module structure over the opposite ring, whose axioms come from associativity, unitality and bilinearity of composition.

The differential `repDifferential` is `A.d` on each homogeneous summand (`repDifferential_of`, `representableModule_d`). Its square is zero because `A.d (A.d b) = 0`, and the Leibniz rule of `A` applied to `A.comp rfl b a` gives the module's Leibniz rule, with sign `(-1)^n` for `b` of degree `n`; `repOf_comp_degree` moves a composite between equal degrees of the direct sum.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.5.6 | `representableModule` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/DifferentialGraded/Representable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
