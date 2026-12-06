# Finite type algebras over a Noetherian ring

Module `StacksFrontier.RingTheory.PseudoCoherentMap.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.PseudoCoherent.of_finiteType` shows that any finite type algebra over a Noetherian ring, in the same universe, is pseudo-coherent; only the base needs to be Noetherian. The algebra in degree zero has bounded-above, finite cohomology, which is the relative pseudo-coherence criterion in this setting.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067I](https://stacks.math.columbia.edu/tag/067I) | `of_finiteType` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.3 | `of_finiteType` | third example, affine |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
