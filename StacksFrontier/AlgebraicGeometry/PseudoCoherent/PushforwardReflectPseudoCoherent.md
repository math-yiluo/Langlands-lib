# Reflecting pseudo-coherence along a closed embedding of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardReflectPseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose the underlying map of a ringed-space morphism i is a closed embedding and the pushed-forward structure sheaf, placed in degree zero, is pseudo-coherent on the target. Then `isPseudoCoherentFrom_of_derivedPushforwardOXMod` shows that if the derived pushforward of E is m-pseudo-coherent, E is m-pseudo-coherent on the source.

One works locally where the cohomology of the pushed-forward object is bounded above. Pushforward reflects vanishing, yielding the same local bound for E. In the resulting finite cohomological window, one uses finite generation of the top cohomology to choose an approximation by a strictly perfect complex. The cone shortens the window, and the triangle criterion gives the desired property by induction. There is no global boundedness hypothesis on E in the final statement.

The induction, `isPseudoCoherentFrom_of_derivedPushforwardOXMod_ind` (on k, where the cohomology of E vanishes above m + k), with its step `isPseudoCoherentFrom_of_cone_reflect`, passes to open subspaces, so it runs under a `HasDerivedCategory` instance for every ringed space; `isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrict` carries the hypothesis on i_*𝒪_Z to opens. `isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded` states the result for a complex K whose cohomology sheaves vanish above some b, and its primed version moves it to an arbitrary choice of derived category through the standard one, with `isPseudoCoherentFrom_singleFunctor_transfer` and `isPseudoCoherentFrom_derivedPushforward_Q_transfer`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09VA](https://stacks.math.columbia.edu/tag/09VA) | `isPseudoCoherentFrom_of_derivedPushforwardOXMod` | Ri_*E m-pseudo-coherent implies E m-pseudo-coherent |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.1.1 | `isPseudoCoherentFrom_of_derivedPushforwardOXMod` | sufficiency: Ri_*E ⇒ E |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardReflectPseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
