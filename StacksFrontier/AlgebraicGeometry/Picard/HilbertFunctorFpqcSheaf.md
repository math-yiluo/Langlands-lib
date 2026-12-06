# Lifting a point through a cartesian square of schemes

Module `StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square `P = A ×_D B` of schemes, `exists_preimage_of_isPullback` shows that if `a ∈ A` and `b ∈ B` have the same image in `D`, then `a` is in the image of `P → A`. The proof takes a point above the compatible pair in the canonical fibre product and transports it to the given pullback square. The module docstring announces the degree-`d` Hilbert functor of points and the separatedness clause of its fpqc sheaf property (Tag 0B95), which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorFpqcSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 1 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
