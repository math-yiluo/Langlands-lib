# The derived tensor–Hom adjunction

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be differential graded algebras over a commutative ring (ring, algebras and modules in one universe) and N a differential graded (A, B)-bimodule. `DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor` shows, with no further hypothesis, that derived tensoring with N, D(A) ⥤ D(B), is left adjoint to the derived Hom functor RHom(N, −) of `derivedHomData`, with the right A-action induced by the left action on N. This is an adjunction of derived categories, not a formula for Hom complexes.

It is the special case of `derivedTensorFunctor_adj_derivedHom`, which gives the adjunction for an arbitrary derived Hom datum `D : DerivedHomData`, assuming the tensor–Hom adjunction on homotopy categories (`hadj`, supplied by `tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor`, Tag 09LN) and that every differential graded B-module has a quasi-isomorphism into a module with property (I) (`hres`, supplied by `exists_propertyI_resolution`, Tag 09KU). The proof applies Mathlib's `CategoryTheory.Adjunction.derived`, whose absoluteness hypotheses come from resolutions. `DifferentialGradedModule.exists_resolution_map_bijective` gives every object of K(A) a quasi-isomorphism from an object out of which the localization functor is bijective on morphisms; it holds unconditionally, from property-(P) resolutions and their left orthogonality to the acyclics. `exists_coresolution_map_bijective_of_propertyI_resolutions` gives the dual statement in K(B) from `hres`, through right orthogonality of modules with property (I) (Tag 09KS).

The module docstring also describes the hom-set form of the adjunction and its specialisation to restriction of scalars (Tag 0BYX); they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LT](https://stacks.math.columbia.edu/tag/09LT) | `derivedTensorFunctor_adj_derivedHomFunctor` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.2 | `derivedTensorFunctor_adj_derivedHomFunctor` | 5.2.3 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorHomAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor_homEquiv`, `DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHom_homEquiv`, `DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedRestriction`, `DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedRestriction_homEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
