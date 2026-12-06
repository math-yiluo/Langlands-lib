# Fully faithful pushforward along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Bridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `i : Z → X` of ringed spaces, assume that the underlying map is a closed embedding and the comorphism `𝒪_X → i_*𝒪_Z` is locally surjective. Then pushforward from `𝒪_Z`-modules to `𝒪_X`-modules is fully faithful: `modulePushforward_fullyFaithful` gives `Nonempty` of `Functor.FullyFaithful`, and the corollaries `modulePushforward_full` and `modulePushforward_faithful`, under the same assumptions, give the two instances.

On the underlying additive presheaves, pushforward is fully faithful because every open of `Z` is the inverse image of an open of `X`. Local surjectivity of the comorphism and the sheaf condition allow a linear morphism between pushforwards to be read as linear over the pushed-forward structure sheaf. Thus the additive preimage is `𝒪_Z`-linear on each open of `Z`. Faithfulness is detected by the underlying additive presheaves.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `modulePushforward_fullyFaithful` | full_faithfulness |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `modulePushforward_full` | full_faithfulness |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `modulePushforward_faithful` | full_faithfulness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Bridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
