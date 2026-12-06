# Flatness under semilinear isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Flatness.ThickeningBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative rings A and A′, a ring isomorphism e : A ≃ A′ and an additive equivalence φ : N ≃ N′ respecting scalar multiplication through e, `Stacks.Flatness.flat_of_ringEquiv` transfers flatness of N′ over A′ to flatness of N over A. The ring isomorphism itself is flat, so N′ is flat after restriction of scalars to A by transitivity. The semilinear equivalence becomes A-linear for this scalar action and transports flatness to N.

The flatness criterion across cartesian thickenings (Tag 0CF3) and its local form, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/ThickeningBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Flatness.essentiallyOfFinitePresentation_and_flat_and_flat_of_ker`, `Stacks.Flatness.essentiallyOfFinitePresentation_stalkMap_of_flat_baseChange_thickening`, `Stacks.Flatness.flat_and_essentiallyOfFinitePresentation_stalkMap_of_isPullback`, `Stacks.Flatness.flat_of_flat_baseChange_thickening`, `Stacks.Flatness.flat_quotient_smul_top_of_surjective`, `Stacks.Flatness.flat_stalkMap_of_flat_baseChange_thickening`, `Stacks.Flatness.ker_comp_iso_inv`, `Stacks.Flatness.ker_le_maximalIdeal`, `Stacks.Flatness.stalkMap_properties_of_flat_baseChange_thickening`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
