# Quasi-coherent modules as filtered colimits of finitely presented modules

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.FinitePresentationColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module F, `FinitePresentationOver` is the category of maps G ⟶ F with G of finite presentation. `finitePresentationOverDiagram` takes their domains and `finitePresentationOverCocone` uses the maps to F. The indexing category is filtered by zero objects, finite sums, and coequalizers of parallel maps between finitely presented modules; it is essentially small.

If X is quasi-compact and quasi-separated and F quasi-coherent, the cocone is checked on stalks, which preserve colimits and detect isomorphisms. `exists_isFinitePresentation_stalk_preimage` lifts each germ to some finitely presented domain via an affine local representative and extension. `exists_hom_stalkAbelianFunctor_map_eq_zero` kills any germ that maps to zero in F after a later step, by lifting through the kernel and then taking a cokernel. These are respectively surjectivity and injectivity of the filtered stalk comparison.

`exists_filtered_diagram_of_isFinitePresentation` produces a small filtered diagram with colimit F. `exists_directed_system_of_isFinitePresentation` reindexes cofinally by a small nonempty directed poset. The stages are finitely presented modules mapping to F, not necessarily submodules. The module docstring also announces that a quasi-coherent module of finite type is a quotient of a finitely presented module, with the quotient map an isomorphism over a quasi-compact open where the module is of finite presentation; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PJ](https://stacks.math.columbia.edu/tag/01PJ) | `exists_filtered_diagram_of_isFinitePresentation` |  |
| [01PK](https://stacks.math.columbia.edu/tag/01PK) | `exists_directed_system_of_isFinitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/FinitePresentationColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finitePresentation_epi`, `AlgebraicGeometry.exists_finitePresentation_epi_isIso_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
