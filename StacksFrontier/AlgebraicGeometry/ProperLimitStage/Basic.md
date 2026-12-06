# Descent of properness with a Chow modification

Module `StacksFrontier.AlgebraicGeometry.ProperLimitStage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be an essentially small cofiltered system with affine transition maps and limit T. Over one stage S₀, take f₀ : X₀ → Y₀ locally of finite type, with S₀, X₀, Y₀ quasi-compact and quasi-separated. `exists_isProper_baseChange_of_isLimit_of_hasChowModification` proves that properness of f₀ after base change to T holds already at a later stage, given `HasChowModification` for f₀ (the conclusion of Chow's lemma, Stacks, Tag 0202). This is Stacks, Tag 081F with that extra hypothesis.

The modification supplies a proper surjection X′ → X₀ and an immersion X′ → ℙⁿ_{Y₀} over Y₀. Over the limit the immersion is a proper monomorphism, hence closed. Descend this closed immersion (`exists_isClosedImmersion_baseChange_of_isLimit`) and separatedness of f₀ (`exists_isSeparated_baseChange_of_isLimit`) and pass to a common later stage using cofilteredness. The modified map there is proper as a closed subscheme of projective space, and the modification is still surjective. `isProper_of_comp_surjective` (for f : X → Y surjective, f ≫ g universally closed, g separated and locally of finite type, g is proper) then applies. The Chow modification is input, not constructed here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GN](https://stacks.math.columbia.edu/tag/03GN) | `isProper_of_comp_surjective` | the properness conclusion: Y is proper over S when also separated and locally of finite type |
| [03GN](https://stacks.math.columbia.edu/tag/03GN) | `AlgebraicGeometry.UniversallyClosed.of_comp_surjective` | the universal closedness conclusion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 V 7.4 | `AlgebraicGeometry.UniversallyClosed.of_comp_surjective` | partial |
| EGA | II 5.4.9 | `AlgebraicGeometry.UniversallyClosed.of_comp_surjective` | more general |
| EGA | IV 2.4.3 | `AlgebraicGeometry.UniversallyClosed.of_comp_surjective` | (v), universally closed |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperLimitStage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
