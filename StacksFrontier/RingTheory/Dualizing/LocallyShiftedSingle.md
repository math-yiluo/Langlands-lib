# Cohomology and derived localization at a prime

Module `StacksFrontier.RingTheory.Dualizing.LocallyShiftedSingle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A`, a prime `𝔭`, `K ∈ D(A)` (modules in any universe) and `n ∈ ℤ`, the private `localizedHomologyAtPrimeIsoGeneric` identifies `H^n(K)_𝔭` with `H^n` of the derived extension of scalars of `K` to `A_𝔭`, viewed as an `A`-module by restriction of scalars. It combines the comparison of cohomology with universe lifting, the localization-of-cohomology isomorphism at the lifted universe, and the comparison of localized lifted modules with the original localization. No finiteness assumption is needed.

The file holds only this lemma. Its module docstring announces the local trivialization of a dualizing complex near a prime with Gorenstein local ring (Tag 0DW9); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocallyShiftedSingle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
