# Splitting when derived fibre cohomology vanishes

Module `StacksFrontier.Homology.Perfect.FibreCriterion.FibreCohomologyVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be a pseudo-coherent object of `D(R)` over a commutative ring R, p a prime and i ∈ ℤ, and suppose `FibreCohomologyVanishes p K i`: K has a bounded-above finite free representative P whose termwise base change to κ(p) (`residueFieldComplex`) has zero cohomology in degree i. Then `exists_localization_iso_biprod_truncGE_truncLE` [stacks 068U] gives f ∉ p such that, writing K_f for the localization of K away from f, the upper truncation `τ_{≥ i+1} K_f` is perfect, is represented by a bounded complex of finite projective `R_f`-modules in degrees ≥ i+1 (so its tensor complexes have no cohomology below i+1), and there is a unique isomorphism `K_f ≅ τ_{≥ i+1} K_f ⊞ τ_{≤ i-1} K_f` compatible with the truncation maps.

The splitting comes from `hom_eq_zero_and_existsUnique_iso_biprod` [stacks 0BCG]: if L has projective amplitude in `[a, b]` (`HasProjectiveAmplitude`), maps from L to an object with cohomology vanishing in degrees ≥ a are zero, and a distinguished triangle `K ⟶ M ⟶ L ⟶ K⟦1⟧` splits when `H^j(K) = 0` for j ≥ a+1, uniquely when this holds for j ≥ a.

The proof uses the fibre vanishing to find f ∉ p for which the degree-(i+1) opcycles of P become projective and `H^i(P)` dies after base change to `R_f`; `localized_upper_representative` then truncates the localized complex, and the splitting lemma applies to the triangle `τ_{≤ i-1} K_f ⟶ K_f ⟶ τ_{≥ i+1} K_f`.

Watch for: nothing is said about the lower part beyond its being `τ_{≤ i-1} K_f`; the pseudo-coherence hypothesis is not used in the proof, since `FibreCohomologyVanishes` already supplies the representative. The module docstring also announces a second fibrewise condition that is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068U](https://stacks.math.columbia.edu/tag/068U) | `exists_localization_iso_biprod_truncGE_truncLE` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.12.1 | `HasProjectiveAmplitude` | special case |
| EGA | III 7.7.12 | `truncGE_bounded_finite_projective` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/FibreCriterion/FibreCohomologyVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 26 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.CohomologyBaseChangeSurjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
