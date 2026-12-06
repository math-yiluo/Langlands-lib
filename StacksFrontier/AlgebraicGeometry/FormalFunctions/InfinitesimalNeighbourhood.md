# Infinitesimal neighbourhoods of a fibre

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.InfinitesimalNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `y ∈ Y`, `stalkQuotient` is `𝒪_{Y,y}/𝔪_yⁿ` and `infinitesimalBase` maps its spectrum to `Y` through the spectrum of the local ring. For `f : X → Y`, `infinitesimalNeighbourhood` is the pullback `Xₙ = X ×_Y Spec(𝒪_{Y,y}/𝔪_yⁿ)`, with its two projections. At `n = 0` the quotient is the zero ring, so `X₀` is empty.

For `n ≤ m`, the quotient map in the opposite direction induces `infinitesimalTransition` from `Xₙ` to `Xₘ`. The projection equations follow by the pullback universal property; testing on both projections proves the identity and composition laws. For `n = 1` the quotient is the residue field, and `fiberIsoInfinitesimalNeighbourhoodOne` identifies the ordinary scheme fibre with `X₁`. These statements do not require `f` proper and do not assert the formal-functions comparison in cohomology. The restricted modules on the `Xₙ` and their coherence, the system as a diagram with its cocone, Noetherianity of the quotient rings, and the closed-immersion and base-change properties of the transitions, all announced in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OD](https://stacks.math.columbia.edu/tag/02OD) | `infinitesimalNeighbourhood` | the infinitesimal neighbourhoods X_n = X ×_Y Spec(𝒪_{Y,y}/𝔪ⁿ) of the fibre, the setup paragraph of the tag. The conclusion -- that the completed stalk of R^p f_* ℱ at y is the limit of the H^p(X_n, ℱ_n) -- is NOT asserted here: see the implementation notes for its three inputs and which of them are now available |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 33 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
