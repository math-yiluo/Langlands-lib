# Finite descent and characteristic-zero comparison of N-1 and N-2

Module `StacksFrontier.RingTheory.Nagata.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an injective module-finite map of domains R ⟶ S with R Noetherian, `isN1_of_finite_of_isN1` and `isN2_of_finite_of_isN2` descend finite normalization (`StacksIsN1`) and the Japanese condition (`IsN2_032k`) from S to R, respectively. The common lemma `isN_core` embeds the integral closure of R in the field under consideration into the integral closure of S in a larger field. The latter is finite over R by transitivity, so its submodule is finite by Noetherianity. The N-1 case embeds Frac(R) into Frac(S). The N-2 case uses a maximal-ideal quotient of the tensor product of Frac(S) with the given finite extension of Frac(R), transported into the universe needed for S's N-2 condition; `isN2_step` treats one finite extension. `isN1_of_le_fg` shows that over a Noetherian ring an integral closure contained in a finitely generated submodule is a finite module.

For a Noetherian domain R with specified fraction field K of characteristic zero, `N1_iff_N2` identifies N-1 and N-2, in the forms `IsN1_032m R K` and `IsN2_032m R K` relative to K. The latter implies the former by taking the trivial extension. For the converse the normalization R′ is finite over R and integrally closed in K. Finite extensions of K are separable, so their integral closures over R′ are finite over R′, and the common lemma gives finiteness over R.

The first module docstring announces descent of N-1 from a Laurent polynomial ring, which is not proved here; a namespace left from it holds only a variable and comments.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [032K](https://stacks.math.columbia.edu/tag/032K) | `isN1_of_finite_of_isN1` | (1) |
| [032K](https://stacks.math.columbia.edu/tag/032K) | `isN2_of_finite_of_isN2` | (2) |
| [032M](https://stacks.math.columbia.edu/tag/032M) | `N1_iff_N2` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 23.1.2 | `N1_iff_N2` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Nagata/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 7 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
