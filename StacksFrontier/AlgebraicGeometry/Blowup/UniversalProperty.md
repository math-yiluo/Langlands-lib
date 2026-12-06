# Uniqueness in the universal property of a blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.UniversalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be ideal-sheaf data on a scheme `S`. The full subcategory `CartierOver I` of schemes over `S` consists of those on which the inverse image of the closed subscheme cut out by `I` is an effective Cartier divisor.

If `b : S′ → S` is separated and an isomorphism over an open `V`, two maps `T → S′` over `S` agree over the inverse image of `V`. When that inverse image is scheme-theoretically dense in `T`, separatedness extends the equality to `T` (`eq_of_comp_eq`, by the argument of [Tag 01RH](https://stacks.math.columbia.edu/tag/01RH)). Cancellation over `V` comes from lifting both restricted maps into the inverse image of `V` in `S′`.

This proves the uniqueness part of [Tag 0806](https://stacks.math.columbia.edu/tag/0806). The terminality theorem `nonempty_isTerminal_of_forall_exists` also requires that `b` belong to the subcategory and that every object admit a map to it. In `exists_nonempty_isTerminal`, which takes `V` to be the complement of the center, the necessary density follows from the supplied hypothesis that the complement of every effective Cartier divisor is scheme-theoretically dense. The file does not construct the blowup or supply these existence hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
