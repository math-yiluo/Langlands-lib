# Pseudo-coherence under closed-embedding derived pushforward

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedPushforwardPseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → X be a morphism of ringed spaces whose underlying map is a closed embedding. Assume i_*𝒪_Z[0] is pseudo-coherent on X. `isPseudoCoherentFrom_derivedPushforwardOXMod` proves that m-pseudo-coherence of E on Z implies m-pseudo-coherence of its derived pushforward, with the same cutoff m. `isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrictHom` transports the structure-module hypothesis to the restricted map on any open of X.

Outside the image, the pushforward restricts to zero. Near points in the image, choose a local strictly perfect approximation of E. Exact pushforward for the closed embedding preserves its cohomology isomorphisms above m and epimorphism in degree m; pushforward of the approximating complex is m-pseudo-coherent by the restricted structure-module hypothesis. Restriction commutes with derived pushforward, so these local approximations imply the result on X. The hypothesis on i_*𝒪_Z[0] is not supplied by the closed embedding alone.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09VA](https://stacks.math.columbia.edu/tag/09VA) | `isPseudoCoherentFrom_derivedPushforwardOXMod` | E m-pseudo-coherent implies Ri_*E m-pseudo-coherent |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.1.1 | `isPseudoCoherentFrom_derivedPushforwardOXMod` | necessity: E ⇒ Ri_*E |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPushforwardPseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
