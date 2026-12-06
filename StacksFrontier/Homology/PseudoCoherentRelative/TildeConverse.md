# Detecting module pseudo-coherence from the associated complex of sheaves

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeConverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` a complex of `R`-modules. `isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex` proves the direction of Stacks 08E7 from sheaves to modules: if the object of `D(𝒪_{Spec R})` given by the associated complex `tildeComplex M` is m-pseudo-coherent, then `M` is m-pseudo-coherent over `R`.

The proof passes to local strictly perfect approximations of `tildeComplex M` itself. `exists_basicOpen_isPseudoCoherentFrom_localizationAway` shrinks such a neighbourhood of a point to a standard open `standardOpen g` = D(g), and `isPseudoCoherentFrom_localizationAway_of_approximation` reads the approximation on `Spec R_g`, through the isomorphism D(g) ≅ `Spec R_g` (`basicOpenIsoSpecAway_inv_ι`), as m-pseudo-coherence of the localization `M_g` over `R_g` (`localizationAwayQIso` identifies derived localization with termwise localization). The good elements `g` generate the unit ideal, since a maximal ideal containing them would lie in none of their D(g); a finite subfamily then does, and Stacks 066D descends m-pseudo-coherence. The module docstring also announces the clause for pseudo-coherence in all degrees, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08E7](https://stacks.math.columbia.edu/tag/08E7) | `isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex` | m-pseudo-coherent, the direction from sheaves to modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeConverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.isPseudoCoherent_of_isPseudoCoherent_tildeComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
