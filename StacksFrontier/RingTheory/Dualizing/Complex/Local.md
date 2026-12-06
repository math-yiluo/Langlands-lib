# Rigidity of linear equivalences on finite-length modules

Module `StacksFrontier.RingTheory.Dualizing.Complex.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every A-linear self-equivalence of finite-length modules over a Noetherian local ring A is naturally isomorphic to the identity. The proof shows that linearity and faithfulness preserve annihilators and that the residue field maps to a copy of itself. From this one identifies the images of the cyclic modules A/𝔪ⁿ with themselves and chooses the isomorphisms compatibly with the quotient transitions.

Every finite-length module is killed by some power of the maximal ideal. Evaluation on the cyclic quotient then represents its elements via Hom out of that quotient, and the compatible identifications give the natural isomorphism claimed by `linearEquivalenceFiniteLengthIsoIdentity`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7P](https://stacks.math.columbia.edu/tag/0A7P) | `linearEquivalenceFiniteLengthIsoIdentity` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Complex/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
