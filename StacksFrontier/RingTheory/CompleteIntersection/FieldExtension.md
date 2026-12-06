# Local complete intersections under field extension

Module `StacksFrontier.RingTheory.CompleteIntersection.FieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field extension `K/k` and any compatible algebra pushout `S'` of `K` and `S` over `k` (`Algebra.IsPushout k K S S'`), `Algebra.IsPushout.isLocalCompleteIntersection_iff` shows that `S'` is a local complete intersection over `K` if and only if `S` is one over `k`. No finite-type hypothesis is needed: each side implies finite type, which ascends and descends along the faithfully flat base change. Then `IsLocalCompleteIntersection.tfae` turns each side into the statement that every local ring at a prime is a complete intersection, and `Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff` matches these prime by prime, faithful flatness giving a prime of `S'` over each prime of `S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SJ](https://stacks.math.columbia.edu/tag/00SJ) | `Algebra.IsPushout.isLocalCompleteIntersection_iff` | The base change `S' = S ⊗_k K` is an arbitrary pushout square `Algebra.IsPushout k K S S'`, the orientation of the sibling 00SM; the source's literal form is `inferInstance`. The source's finite type hypothesis on `S` is omitted: each side of the equivalence implies it. A local complete intersection over a field (Definition 00S9 (2)) is `IsLocalCompleteIntersection`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/FieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
