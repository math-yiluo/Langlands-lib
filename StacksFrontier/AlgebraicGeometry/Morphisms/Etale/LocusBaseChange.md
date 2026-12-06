# The étale locus and its pointwise base-change criterion

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocusBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The locus where `f : X ⟶ S` is étale is open (`AlgebraicGeometry.isOpen_setOf_etaleAt`): an affine chart witnessing étaleness at one point witnesses it at every point in that chart. For f locally of finite presentation, `etaleAt_iff_mem_smoothLocus_and_unramifiedAt` identifies étaleness at a point with membership in the smooth locus and unramifiedness there.

For a Cartesian base change `f′ : X′ ⟶ S′` of f along `g : S′ ⟶ S`, assume f locally of finite presentation and either f or g flat. Then `etaleAt_iff_of_isPullback` says f′ is étale at x′ exactly when f is étale at its image g′(x′) in X. Apply base change to the two criteria separately; only the smooth criterion uses the flatness disjunction. The module docstring also announces the resulting equality of the two loci as sets; the file states only the pointwise equivalence.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.6.1 | `etaleAt_iff_mem_smoothLocus_and_unramifiedAt` |  |
| EGA | IV 17.6.2 | `etaleAt_iff_mem_smoothLocus_and_unramifiedAt` | more general |
| SGA | 3 XI 1.4 | `etaleAt_iff_mem_smoothLocus_and_unramifiedAt` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Etale/LocusBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.setOf_etaleAt_eq_preimage_of_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
