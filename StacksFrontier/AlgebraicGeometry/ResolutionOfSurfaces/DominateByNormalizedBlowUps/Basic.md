# Dominating surface modifications by normalized point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.DominateByNormalizedBlowUps.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a two-dimensional Noetherian Nagata scheme and f : Y → X proper and birational. Then `exists_normalizedBlowUpChain_dominating` constructs a chain g : Z → X starting with the normalization of X followed by finitely many normalized blowups at closed points, together with a factorization Z → Y → X of g. The target of this theorem is domination over X, not regularity of Z. The chain is taken with respect to `finite_irreducibleComponents_isCompactOpen_of_isNoetherian`, which says that on a Noetherian scheme every quasi-compact open has finitely many irreducible components.

The proof first lifts the problem to the normalizations. On the normal models, it inducts on the number of nonclosed points mapping to closed points. A contracted point has a discrete valuation stalk and a residue transcendental over the residue field of its image. Successive blowups at its centers, tracked by the valuation of a denominator, lead to a strict decrease in the number of contracted points. With no such points, the proper birational comparison on the normal models is an isomorphism.

The module docstring also announces the extension of a rational map from such a surface to a scheme proper over the base along a chain of normalized blowups; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BBT](https://stacks.math.columbia.edu/tag/0BBT) | `exists_normalizedBlowUpChain_dominating` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.4.1 | `finite_irreducibleComponents_of_isProper` | special case |
| EGA | II 6.3.9 | `isNormal_normalizationScheme` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/DominateByNormalizedBlowUps/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 145 declarations of the source file 119 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
