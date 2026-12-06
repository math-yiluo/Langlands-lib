# Flatness and finite presentation for finite locally free base change

Module `StacksFrontier.AlgebraicGeometry.SectionsIso.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite locally free morphism `g : S′ ⟶ S` with affine target S, `flat_and_finitePresentation_of_isFiniteLocallyFree` shows that the induced map on global function rings (stated for any ring map equal to `g.appTop`) is flat and makes the source global function ring a finitely presented module over the target global function ring, the module-theoretic content of Tag 02KB. The proof transports g to the spectrum of the target's global functions and reads the finite locally free condition there. The companion lemma `appLE_top_eq_appTop` identifies the section map between top opens with the global function map. The module docstring also announces the descent of bijectivity of the comparison map on sections and the base-change isomorphism on global sections of Tag 0CKW; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 VIII 7.6 | `flat_and_finitePresentation_of_isFiniteLocallyFree` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsIso/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Tag0CKW.isIso_globalSectionsBaseChange_of_finiteLocallyFree`, `Stacks.Tag0CKW.isIso_pushoutSection_of_iSup_eq`, `Stacks.Tag0CKW.isIso_pushoutSection_of_isAffineOpen_base`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
