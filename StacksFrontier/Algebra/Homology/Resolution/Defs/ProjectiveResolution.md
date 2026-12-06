# Projective resolutions of complexes

Module `StacksFrontier.Algebra.Homology.Resolution.Defs.ProjectiveResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CochainComplex.IsProjectiveResolution α` is a predicate on a given map `α : P ⟶ K` of integer-indexed cochain complexes in an abelian category. It extends `QuasiIso α` and requires a bound `n` for which `P.IsStrictlyLE n` and projectivity of every term of `P`. The bound concerns terms, not cohomology: `P.X m` vanishes for all `m > n`.

The definition does not assume enough projectives or impose a separate bound on `K`. Mathlib's `CategoryTheory.ProjectiveResolution` instead resolves an object using a natural-number-indexed chain complex.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0644](https://stacks.math.columbia.edu/tag/0644) | `IsProjectiveResolution` | The case of a complex; for an object it is `ProjectiveResolution`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.8 | `IsProjectiveResolution` | projective case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/Defs/ProjectiveResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
