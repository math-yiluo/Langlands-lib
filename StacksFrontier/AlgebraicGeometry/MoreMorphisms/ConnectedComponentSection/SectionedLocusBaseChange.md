# The locus of a sectioned base change

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.SectionedLocusBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definitions `ofSection` and `sectionedPullback` package a section or the section of a base change supplied by a factorization. The lemma `sectionedPullback_locus_eq_preimage` compares the selected loci for compatible sections along a Cartesian base change. A geometrically connected fibre lies entirely in the selected locus (`mem_locus_of_geometricallyConnected_fiber`, `mem_sectionedPullback_locus_of_fiber`), and `locus_congr_of_cross_component` equates the two loci over points where the two sections select the same component.

The constructibility and openness statements for the locus (`isLocallyConstructible_locus`, `isOpen_locus`) are `Statement055P` and `Statement055R` applied as inputs. In particular the file gives openness for sectioned pullbacks (`sectionedPullback_locus_isOpen`) under the supplied openness statement and the flatness, finite-presentation and geometric reducedness conditions. With these conditions, `g : Z → Y` finite locally free and the fibre of f at y geometrically connected, `exists_nhd_cross_section` gives an open neighbourhood of y over which the two tautological sections of the base change along Z ×_Y Z → Y select the same fibrewise connected component; the proof uses that the projection Z ×_Y Z → Y is closed.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 4.2 | `sectionedPullback_locus_eq_preimage` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/SectionedLocusBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
