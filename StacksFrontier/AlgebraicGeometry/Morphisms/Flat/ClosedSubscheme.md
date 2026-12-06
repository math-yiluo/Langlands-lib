# Flat closed subschemes and generalization-stable closed subsets

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.ClosedSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `support_bijOn_flat_closedImmersions` proves that taking the support of an ideal sheaf (`I.support`) is a bijection (`Set.BijOn`) from the ideal sheaves `I : X.IdealSheafData` with `I.subschemeι` flat onto the closed subsets of `X` stable under generalization. A flat immersion has generalization-stable image. On each affine open flatness of the quotient characterizes pure ideals, which are determined by their zero loci; conversely a closed generalization-stable locus gives a pure ideal. The affine ideals glue by compatibility of pure ideals with localization and uniqueness for the fixed locus.

For an ideal sheaf `I` with `I.subschemeι` flat, `existsUnique_lift_of_flat_closedImmersion` lifts any morphism `g : Y ⟶ X` whose set-theoretic image lies in `I.support` uniquely to a morphism `Y ⟶ I.subscheme`. The base change `Y ×_X I.subscheme ⟶ Y` is flat, monic and surjective, hence an isomorphism. Uniqueness follows from monicity of the closed immersion.

The canonical closed subscheme structure on a connected component, announced in the module docstring, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04PW](https://stacks.math.columbia.edu/tag/04PW) | `support_bijOn_flat_closedImmersions` | bijection |
| [04PW](https://stacks.math.columbia.edu/tag/04PW) | `existsUnique_lift_of_flat_closedImmersion` | factorization |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 4.1.8 | `existsUnique_lift_of_flat_closedImmersion` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/ClosedSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 11 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.connectedComponentIdealSheaf`, `AlgebraicGeometry.eq_connectedComponentIdealSheaf_of_flat`, `AlgebraicGeometry.flat_subschemeι_connectedComponentIdealSheaf`, `AlgebraicGeometry.range_subschemeι_connectedComponentIdealSheaf`, `AlgebraicGeometry.support_connectedComponentIdealSheaf`, `AlgebraicGeometry.support_connectedComponentIdealSheaf_aux`, `stableUnderGeneralization_connectedComponent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
