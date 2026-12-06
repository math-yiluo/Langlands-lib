# Maps on standard opens for a graded ring homomorphism

Module `StacksFrontier.AlgebraicGeometry.ProjMapData.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of `ℕ`-graded rings, with `A` and `B` their underlying rings, and let `mapHom 𝒜 ℬ ψ` be the morphism to `Proj 𝒜` that it induces on its domain of definition `mapDomain 𝒜 ℬ ψ`, the union of the standard opens `D₊(ψ f)` of `Proj ℬ` for homogeneous `f` of positive degree; `ψ` need not define a morphism on all of `Proj ℬ`. For `f ∈ 𝒜 d` with `0 < d`, `awayToSection_comp_appLE_mapHom` says that on `D₊(ψ f)` the morphism acts on sections through the map `𝒜_(f) → ℬ_(ψ f)` of degree-zero homogeneous localizations. This is the standard-open part of Stacks 01MY (2), with no hypothesis on `ψ`.

It is deduced from `awayToSection_appLE_iff`: for any morphism `p` from the domain of definition to `Proj 𝒜` under which the preimage of `D₊(f)` contains `D₊(ψ f)`, that square of sections holds exactly when `p` restricted to `D₊(ψ f)` is the affine morphism `mapAwayHom` induced by `𝒜_(f) → ℬ_(ψ f)`. The proof uses that `D₊(ψ f)` is an affine open of the domain (`isAffineOpen_preimage_basicOpen`), faithfulness of `Spec`, and cancellation of the open immersion `Proj.awayι` (`basicOpenToSpec_comp_awayι`).

The module docstring also announces the uniqueness of the morphism characterized by part (2); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MY](https://stacks.math.columbia.edu/tag/01MY) | `awayToSection_comp_appLE_mapHom` | part (2), localization map on standard opens |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjMapData/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistChain.eq_mapHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
