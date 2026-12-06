# From an integral Segre monomorphism to relative embeddings

Module `StacksFrontier.AlgebraicGeometry.Segre.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be schemes over S, with X proper and Y separated over S. A monomorphism X → Y over S is a closed immersion (`isClosedImmersion_of_mono_of_isProper_of_comp`): it is proper by the composition criterion and then a proper monomorphism. The fibre product of two integral projective spaces is proper over the terminal scheme (`isProper_terminal_from_pullback`), so any monomorphism from it into an integral projective space is a closed immersion (`isClosedImmersion_of_mono_projectiveSpaceZ`). Hence the hypothesis `HasSegreMonoZ` gives `HasSegreEmbeddingZ` (`hasSegreEmbeddingZ_of_hasSegreMonoZ`); `HasSegreMonoZSharp`, the version with target dimension nm + n + m, gives `HasSegreMonoZ`.

Pullback to any base scheme S turns a closed immersion of the integral models into a closed immersion `ℙⁿ_S ×_S ℙᵐ_S ⟶ ℙᴺ_S` over S (`exists_isClosedImmersion_pullback_projectiveSpace_of_projectiveSpaceZ`), so `HasSegreEmbeddingZ` gives `HasSegreEmbedding S` for every S (`hasSegreEmbedding_of_hasSegreEmbeddingZ`). The comparison uses the pullback descriptions of the projective spaces and of their fiber products, through the associativity of cartesian squares `IsPullback.of_isPullback_four`. This file carries out the reduction; it does not construct the integral Segre monomorphism. The module docstring also announces the closed-immersion statements with target dimension nm + n + m; they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.12.6 | `isClosedImmersion_of_mono_of_isProper_of_comp` | (b)⇒(a) |
| EGA | IV 8.11.5 | `isClosedImmersion_of_mono_of_isProper_of_comp` | b ⇒ a |
| SGA | 3 VIB 1.4.2 | `isClosedImmersion_of_mono_of_isProper_of_comp` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 11 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.HasSegreEmbeddingSharp`, `AlgebraicGeometry.HasSegreEmbeddingSharp.hasSegreEmbedding`, `AlgebraicGeometry.HasSegreEmbeddingZSharp`, `AlgebraicGeometry.HasSegreEmbeddingZSharp.hasSegreEmbeddingZ`, `AlgebraicGeometry.hasSegreEmbeddingSharp_of_hasSegreEmbeddingZSharp`, `AlgebraicGeometry.hasSegreEmbeddingZSharp_of_hasSegreMonoZSharp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
