# The data of a Tate resolution

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `DividedPowers.TateResolution.Resolution R S σ φ` specifies a Tate resolution of a commutative R-algebra S extending a prescribed R-algebra map φ : R[xᵢ, i ∈ σ] → S (Tag 09PN). The carrier is a strictly graded-commutative differential graded algebra, free as a module over the base ring in each degree, with divided powers compatible with the differential. Its degree-zero part is the image of a map `coefficient` from R[xᵢ], and it has a graded divided power polynomial presentation over that algebra.

The augmentation is surjective, extends the prescribed map, and kills positive degrees and boundaries. Degree-zero elements in its kernel are differentials of degree-one elements, and every cycle of positive degree n is the differential of an element of degree n + 1. This is the specification of a resolution, not a proof of existence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
