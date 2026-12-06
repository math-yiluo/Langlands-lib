# Local tests for perfection and Tor amplitude

Module `StacksFrontier.Homology.Perfect.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPerfect_of_localizationSpan` [stacks 066Y]: if finitely many elements f_i generate the unit ideal of a commutative ring R and every derived localization `K ⊗_R R_{f_i}` is perfect, then K is perfect. The proof descends pseudo-coherence, and replaces descending a flat representative by checking on a bounded-above finite free representative that the cohomology of K vanishes outside a common window and that the bottom cokernel is flat, so that a truncation is a flat representative.

`isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes` [stacks 068V]: for pseudo-coherent K and a, b ∈ ℤ, the conjunction of perfectness, a flat representative supported in [a, b] (`HasFlatRepresentative`) and termwise Tor amplitude in [a, b] of every bounded-above flat representative is equivalent to `FibreCohomologyVanishes p K i` for every prime p and every i outside [a, b], and that in turn is equivalent to the same condition at maximal ideals only. The forward direction compares a finite free representative with a projective one in [a, b] by a homotopy equivalence; the backward direction applies [stacks 068U] in degree a − 1 at each maximal ideal to get a finite principal cover on which the localizations have flat representatives, and descends along it.

The module docstring also announces faithfully flat descent of perfectness, a stalkwise criterion and a comparison of `FibreCohomologyVanishes` with the canonical derived fibre, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066Y](https://stacks.math.columbia.edu/tag/066Y) | `isPerfect_of_localizationSpan` |  |
| [068V](https://stacks.math.columbia.edu/tag/068V) | `isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 14 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 10 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
