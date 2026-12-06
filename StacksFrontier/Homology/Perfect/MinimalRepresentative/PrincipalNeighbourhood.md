# Minimal-rank free models on a principal neighbourhood

Module `StacksFrontier.Homology.Perfect.MinimalRepresentative.PrincipalNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_away_bounded_free_complex_representing` [stacks 0BCD]: for a perfect object K of `D(R)` and a prime p, the dimensions dᵢ of the cohomology of the derived fibre `K ⊗ᴸ_R κ(p)` are finite and nonzero in only finitely many degrees, and there is f ∉ p with a strictly bounded complex over `R_f` whose degree-i term is free of rank dᵢ and which represents `K ⊗ᴸ_R R_f`. The proof takes the minimal model over the localization at p, compares it with a bounded finite projective representative and descends the finite homotopy-equivalence data to one principal localization. `exists_away_bounded_free_complex_representing_of_datum` is the same statement for arbitrary derived extension-of-scalars data, the complex representing `Df.functor.obj K` for every datum Df along R → R_f. This does not assert that the same ranks are minimal at every other prime in the neighbourhood.

The module docstring also announces a result for bounded below pseudo-coherent objects [stacks 0BYP], which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BCD](https://stacks.math.columbia.edu/tag/0BCD) | `exists_away_bounded_free_complex_representing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/MinimalRepresentative/PrincipalNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 13 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
