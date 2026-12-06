# Composition of strict-transform schemes

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.CompositionScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S, let b : S₁ → S and c : S₂ → S₁ be composable, and let `e` identify c ≫ b with d : T → S over S; take ideal sheaves E, E′, E″ on S₁, S₂, T. `Stacks.StrictTransform.schemeToBase f b E` is the strict transform of X along b as a scheme over S₁: its closed immersion into X ×_S S₁ followed by the projection. `iso_preimage_exceptionalComplement`: if, on the iterated base change, the inverse image of the exceptional preimage for E″ is the union of the inverse image of the one for E and the one for E′ (hypothesis `hZ`), then the open complements satisfy the corresponding intersection formula.

`exists_scheme_iso_comp`: assume `hZ`, quasi-compactness of the inclusions of the exceptional complements for E (in X ×_S S₁) and for E′ (in the base change of the first strict transform along c), and that the projection from the latter exceptional complement to the first strict transform is an open immersion. Then the strict transform along c of the first strict transform is isomorphic to the strict transform of X along d, compatibly with their closed immersions into the identified base changes. Each strict transform is the scheme-theoretic image of its exceptional complement (`ideal_eq_ker_ι`); the proof identifies the open where neither transform changes anything with a scheme-theoretically dense open of the iterated strict transform, and compares the two closed subschemes through their kernels.

`strictTransform_comp_blowUp` (Tag 080I part (2)): for b the blowup of S in I, c the blowup of Bl_I S in J, an ideal sheaf K on S with Supp K = Supp I ∪ b(Supp J), and an isomorphism `e` over S from the composite of the two blowups to the blowup in K, the iterated strict transform of X is isomorphic to the strict transform of X in K, compatibly with the projections to X and, through `e`, to the blowups. The hypotheses of `exists_scheme_iso_comp` are all discharged for blowups; K and `e` are inputs, not constructed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080I](https://stacks.math.columbia.edu/tag/080I) | `strictTransform_comp_blowUp` | part (2): strict transform of a scheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 X 2.4 | `schemeToBase` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
