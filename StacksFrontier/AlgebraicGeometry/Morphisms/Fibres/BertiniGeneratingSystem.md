# Generation by a linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a linear system `ψ : V → Γ(X, L)` on an invertible module, `GeneratesBy` means that the germs of the sections indexed by a family in V generate each stalk of L; `Generates` uses all of V. By `generatesBy_of_mem_span`, if a generating family lies in the span of a second family, the second also generates. At each point the vectors whose section germs lie in `𝔪_xL_x` form a submodule, so simultaneous vanishing propagates to the span. Thus `generates_iff_generatesBy_of_span_eq_top` and `generates_iff_generatesBy_basis` allow any spanning family or basis to be used; `generatesBy_basis` is the direction from `Generates` to a basis.

For a section s of an invertible module L, `notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen` proves `X_s ⊆ X \ |Z(s)|`: in a local frame the coefficient of s is a unit at any point of `X_s`. Only this inclusion is asserted here.

The module docstring also announces the emptiness of the common zero locus, the transfer of generation between bases and the nonemptiness of the open of a rational point; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGeneratingSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.basisSections`, `Stacks.Bertini.FamilyDivisors.commonZeroSet_eq_empty_of_generates`, `Stacks.Bertini.FamilyDivisors.exists_rationalPointCoeff_ne_zero_of_generates`, `Stacks.Bertini.FamilyDivisors.generatesBy_basis_of_generatesBy`, `Stacks.Bertini.FamilyDivisors.generatesStalks_basisSections`, `Stacks.Bertini.FamilyDivisors.generates_iff_generatesBy_id`, `Stacks.Bertini.FamilyDivisors.nonempty_rationalPointOpen_of_generates`, `Stacks.Bertini.FamilyDivisors.notMem_divisorSet_of_mem_nonvanishingOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
