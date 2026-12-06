# Pseudo-coherence relative to a base ring

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type algebra A over a commutative ring R, an object K of D(A) is relatively m-pseudo-coherent (`IsRelativelyPseudoCoherentFrom`) if its restriction of scalars along every surjective R-algebra map R[x₁, …, xₙ] → A is m-pseudo-coherent. Relative pseudo-coherence (`IsRelativelyPseudoCoherent`) requires this in every integer degree. The module notions `IsModuleRelativelyPseudoCoherentFrom` and `IsModuleRelativelyPseudoCoherent` apply these conditions to the A-module placed in degree zero. R, A and the module carriers lie in one universe. The file also proves that ordinary m-pseudo-coherence is invariant under isomorphism in the derived category (`isPseudoCoherentFrom_of_iso`, `isPseudoCoherentFrom_iso_iff`), by composing the approximation with the isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [065I](https://stacks.math.columbia.edu/tag/065I) | `IsRelativelyPseudoCoherentFrom` | (1) |
| [065I](https://stacks.math.columbia.edu/tag/065I) | `IsRelativelyPseudoCoherent` | (2) |
| [065I](https://stacks.math.columbia.edu/tag/065I) | `IsModuleRelativelyPseudoCoherentFrom` | (3) |
| [065I](https://stacks.math.columbia.edu/tag/065I) | `IsModuleRelativelyPseudoCoherent` | (4) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `PseudoCoherence.isModuleRelativelyPseudoCoherent_iff_forall`, `PseudoCoherence.isRelativelyPseudoCoherent_iff_forall`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
