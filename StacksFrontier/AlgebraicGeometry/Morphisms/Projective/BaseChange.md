# Base change of projective bundles and projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `E` on `S`, with quasi-coherent homogeneous pieces of its symmetric algebra, `ProjectiveBundlePresentationsAgree` asserts that the bundles constructed by `Stacks.SymGraded.schemeProjectiveBundle` and `Stacks.RelativeProj.projectiveBundle` are isomorphic over `S`. The theorem `projectiveBundlePresentationsAgree` compares the graded section rings on affine opens by maps that are the identity on each summand; the maps respect restrictions and the degree-zero base maps, so the comparisons glue.

`ProjectiveBundleBaseChangeComparison` asserts that, for any `g : S' ⟶ S` and a quasi-coherent `E'` identified with `g* E`, with the quasi-coherent pieces supplied on both sides, the bundle of `E'` is isomorphic over `S'` to the pullback of the bundle of `E`. `projectiveBundleBaseChangeComparison_of_presentationsAgree` transports the cartesian square for the second presentation along the two isomorphisms. `projectiveBundleBaseChangeComparison` then applies the proved agreement. This is the bundle isomorphism of Tag 01O3 for these symmetric algebras; it does not assert an isomorphism of the graded sheaves of twists.

`StacksIsProjective.pullback_fst` uses this comparison to prove projectivity after arbitrary base change: pull back the closed immersion and use preservation of quasi-coherence and finite type of the module. `StacksIsProjective.comp_iso` and `StacksIsProjective.of_isPullback` transport the result to any cartesian square. `StacksIsProjective.isLocallyProjective` uses the single open comprising the whole base. The base-change result here is for the projective predicate, not for the locally projective predicate. The module docstring also announces Tag 0C4Q (if `f ≫ g` is projective and g is separated then f is projective); the file does not prove it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02V6](https://stacks.math.columbia.edu/tag/02V6) | `StacksIsProjective.pullback_fst` | projective |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.1.3 | `projectiveBundleBaseChangeComparison` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Projective/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsLocallyProjective.pullback_fst`, `AlgebraicGeometry.IsProjective.of_comp`, `AlgebraicGeometry.isStableUnderBaseChange_isProjective`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.comp_iso` is `AlgebraicGeometry.StacksIsProjective.comp_iso` here; `AlgebraicGeometry.IsProjective.isLocallyProjective` is `AlgebraicGeometry.StacksIsProjective.isLocallyProjective` here; `AlgebraicGeometry.IsProjective.of_isPullback` is `AlgebraicGeometry.StacksIsProjective.of_isPullback` here; `AlgebraicGeometry.IsProjective.pullback_fst` is `AlgebraicGeometry.StacksIsProjective.pullback_fst` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
