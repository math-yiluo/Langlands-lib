# Passing pseudo-coherence to the associated complex of sheaves

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildePseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `M` a complex of R-modules and `tildeComplex M` its termwise associated complex on `Spec R`. `isPseudoCoherentComplexFrom_tildeComplex`: if `M` is m-pseudo-coherent over R, then `tildeComplex M` is an m-pseudo-coherent complex of `𝒪_{Spec R}`-modules; `isPseudoCoherentFrom_tildeComplex` gives the same for its image in the derived category, the direction of Stacks 08E7 from modules to sheaves.

The witness of m-pseudo-coherence over R is a derived morphism from a bounded finite free complex `E`; it is written as a left fraction `Q(γ) ≫ Q(s)⁻¹` of morphisms of complexes with `s` a quasi-isomorphism, and `γ` inherits the cohomology conditions (isomorphisms above m, an epimorphism in degree m). Since M ↦ M^~ is exact, these survive termwise application; `tildeComplex E` is strictly perfect (using `finite_support_of_isBoundedFiniteFree`), and the imported common core of Stacks 08CC turns the pair into local strictly perfect approximations.

`isPseudoCoherentComplexFrom_tildeComplex_of_isPseudoCoherentFrom` (Stacks 08CC (2) on `Spec R`): if the derived object of `tildeComplex M` is m-pseudo-coherent, the local strictly perfect approximations may be taken into `tildeComplex M` itself. The module docstring also announces the version for pseudo-coherence in all degrees, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08E7](https://stacks.math.columbia.edu/tag/08E7) | `isPseudoCoherentFrom_tildeComplex` | m-pseudo-coherent, the direction from modules to sheaves |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildePseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.isPseudoCoherent_tildeComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
