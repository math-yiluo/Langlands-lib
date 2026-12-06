# Normalization as a coproduct of normalized irreducible components

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

`Scheme.reducedComponent` gives each irreducible component Z of X the reduced closed subscheme structure cut out by its vanishing ideal. The closed immersion `Scheme.reducedComponentι` has image Z and carries the generic point to the generic point of Z. The subscheme is integral and its quasi-compact opens have finitely many irreducible components. The map factors by a closed immersion `Scheme.reducedComponentToReduction` through the reduction of X. The latter has the same generic points as X under its canonical homeomorphism.

The induced map from the coproduct of these reduced components to the reduction, `Scheme.reducedComponentsToReduction`, is birational (`Scheme.isBirational_reducedComponentsToReduction`). It bijects the generic points, and at each generic point the corresponding closed immersion gives a surjective map from a field on stalks, hence an isomorphism.

`Scheme.isIntegralHom_normalization` proves that X's normalization morphism is integral under the hypothesis that every quasi-compact open of X has finitely many irreducible components, by integrality of the structural morphism of relative normalization. The coproduct `Scheme.sigmaNormalizationReducedComponent` of the component normalizations is normal. Its map to the reduction, `Scheme.sigmaNormalizationToReduction`, is birational by composition, and integral under the same finiteness hypothesis. Each summand is integral over the reduction; only finitely many summands can meet a given affine open there, by `Scheme.finite_setOf_irreducibleComponents_inter_nonempty`: an open with finitely many irreducible components meets only finitely many components of X, since distinct components leave distinct traces on it.

`Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational` identifies an integral morphism Y ⟶ X from a normal scheme Y with X's normalization, over X. It assumes finitely many irreducible components on each quasi-compact open of X and its inverse image, and birationality on each such restriction. It first identifies the two normalization schemes, then uses normality of Y to identify Y with its own normalization.

`Scheme.exists_iso_normalizationScheme_sigma_reducedComponent` (Tag 0CDV) identifies X's normalization with the coproduct of the component normalizations over X, assuming component finiteness on every quasi-compact open of X. It applies the preceding criterion over the reduction, then transports the isomorphism to X (Tag 035O).

## Watch for

X need not be reduced. The birationality statements for the coproduct maps are over the reduction, not over a potentially nonreduced X. The module docstring also lists a separate disjoint-union theorem for Tag 035Q part (1); that declaration is not here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CDV](https://stacks.math.columbia.edu/tag/0CDV) | `exists_iso_normalizationScheme_sigma_reducedComponent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.1.2 | `reducedComponent` | partial |
| SGA | 4 IX 5.6 | `reducedComponent` | The schemes Y_i |
| EGA | II 6.5.1 | `isIntegral_reducedComponent` | partial |
| EGA | IV 17.15.14.1 | `exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational` | (i) |
| SGA | 3 X 5.14.0 | `sigmaNormalizationToReduction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Components.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 30 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.exists_iso_sigma_isIntegral_isNormal_normalizationScheme`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
