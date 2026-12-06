# Locality of K-injective complexes and right derivation

Module `StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex I in an abelian category, `isKInjective_tfae` equates K-injectivity with locality for quasi-isomorphisms in the homotopy category and with bijectivity of localization on maps into I. Locality means that precomposition by any quasi-isomorphism induces a bijection on maps into I. The proof uses right orthogonality to the acyclic complexes; conversely, maps from acyclic complexes become zero under localization, so injectivity on maps into I forces them to vanish already in the homotopy category.

If every complex has a quasi-isomorphism to a K-injective one, `Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective` shows that an arbitrary functor F from the homotopy category has a pointwise right derived functor with respect to quasi-isomorphisms, and that for any localization functor L and any right derived functor (RF, α) of F, the map α at each K-injective complex is an isomorphism. For K-injective I, every localization functor L is bijective on maps into I (`map_bijective_of_isKInjective`), so the identity of L(I) is terminal in the index category of the pointwise Kan extension at L(I); definedness passes to any complex along its quasi-isomorphism to I.

The module docstrings also announce a formulation through essentially constant ind-objects and a two-out-of-three theorem for distinguished triangles; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [070I](https://stacks.math.columbia.edu/tag/070I) | `isKInjective_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.5.3 | `map_bijective_of_isKInjective` | (b), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.exists_isRightDerivedValueAt_and_isIso_of_isKInjective`, `CategoryTheory.Functor.isRightDerivable_and_computesRightDerived_of_exists_quasiIso_isKInjective`, `CategoryTheory.coconeOfDiagramTerminal_ι_app_self`, `CategoryTheory.exists_mem_hom_to_of_isLocal`, `CategoryTheory.hasTwoOutOfThreeProperty_quasiIso`, `CategoryTheory.isRightDerivedValueAt_coconeOfDiagramTerminal`, `CategoryTheory.isTerminalUnderMk`, `CochainComplex.isKInjective_two_out_of_three_of_distTriang`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
