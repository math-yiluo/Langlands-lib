# Flat base change of the relative normalization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a cartesian square with vertical map `a : X ⟶ Z` quasi-compact and quasi-separated and base change `u : Z′ ⟶ Z` flat, suppose `𝒪_Z ⟶ a_*𝒪_X` is an isomorphism. `isIso_app_of_isPullback_of_flat` gives an isomorphism on section rings over an affine open of Z′ lying over an affine open of Z. The section pushout for flat base change has an isomorphism as one leg, so the opposite leg is an isomorphism. These affines and their principal opens give the sheaf isomorphism `isIso_c_of_isPullback_of_flat` for the base-changed map.

For `f : X ⟶ S` universally closed and quasi-separated and `g : T ⟶ S` flat, `isIso_normalizationPullback` proves that the canonical morphism from the relative normalization of the pullback to the pullback of the relative normalization is an isomorphism. Apply the pushforward result to the first factor `X ⟶ S′`, whose structure sheaf pushes forward to `𝒪_S′`. The affine section comparison for the normalization morphisms identifies the two models after base change. The result requires flatness of g, not of f. It is an instance. The module docstring also lists this isomorphism packaged as an identification over T of the two factorizations; that is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GY](https://stacks.math.columbia.edu/tag/03GY) | `isIso_normalizationPullback` | flat_base_change |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.4 | `isIso_c_of_isPullback_of_flat` | partial |
| EGA | III 4.3.4 | `isIso_c_toNormalizationBaseChange` | the clause, special case |
| EGA | III 4.3.4 | `isIso_normalizationPullback` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SteinFactorization.normalizationPullbackIso`, `Stacks.SteinFactorization.toNormalization_normalizationPullbackIso_hom_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
