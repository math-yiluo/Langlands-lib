# Relative finite presentation of modules

Module `StacksFrontier.RingTheory.FinitePresentation.Relative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative `R`-algebra `A` and an `A`-module `M`, relative finite presentation tests `M` over a polynomial algebra mapping onto `A`.

`Module.FinitePresentationRel R A M` asks for a surjection of `R`-algebras `MvPolynomial (Fin n) R → A` such that restriction of scalars makes `M` finitely presented over the polynomial ring. `Module.FinitePresentationRel.AllPresentations` quantifies over every such surjection. `Module.FinitePresentationRel.AllFPCovers` quantifies over surjections from finitely presented `R`-algebras, with a universe parameter for the covering algebra.

`Module.FinitePresentationRel.finitePresentation` proves finite presentation over `A` from the relative condition. `Module.finitePresentationRel_iff` gives the equivalence when `A` is finitely presented over `R`.

The proofs use `Module.finitePresentation_of_compHom` to pass finite presentation to the target of a surjective ring map, and `Module.finitePresentation_compHom` to restrict scalars along a surjection with finitely generated kernel; `Module.finitePresentation_compHom_comp` does the latter for a composite `g ∘ p` with `p` such a surjection. These follow from the finite generation of presentation kernels and transitivity of finite presentation.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05GZ](https://stacks.math.columbia.edu/tag/05GZ) | `Module.FinitePresentationRel` |  |
| [05GY](https://stacks.math.columbia.edu/tag/05GY) | `Module.FinitePresentationRel.finitePresentation` | the final conclusion, that a module finitely presented relative to R is a finitely presented A-module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FinitePresentation/Relative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.FinitePresentationRel.of_finite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
