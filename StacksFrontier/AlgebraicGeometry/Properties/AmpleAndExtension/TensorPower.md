# Nonvanishing of tensor products and positive powers

Module `StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.TensorPower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The construction `tensorSections` takes two global module sections to their pure tensor in the sheaf tensor product. By `tensorSections_nonvanishing_iff` its germ is outside the maximal-ideal submodule exactly when both factor germs are outside their respective maximal-ideal submodules. On residue fibres this is the nonvanishing criterion for a pure tensor over a field; the assertion does not need invertible factors. The criterion is also invariant under module isomorphisms by `nonvanishingLocus_iso`.

For invertible L, a section of `L^(⊗n)` with `n ≥ 0`, and `m ≥ 1`, `exists_section_power_nonvanishingOpen_eq` gives a section of `L^(⊗nm)` with the same nonvanishing open. Form the m-fold tensor of the section and compare iterated powers with the single power of exponent nm. No ampleness of L is needed. `exists_sections_tensorPower_nonvanishingOpen_eq` is the same statement with the scheme as an explicit argument.

The module docstring announces that L is ample if and only if a positive tensor power is, and that ampleness depends only on the isomorphism class; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/TensorPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 20 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ample_of_moduleIso`, `AlgebraicGeometry.ample_of_power_isAmple`, `AlgebraicGeometry.isAmple_iff_of_moduleIso`, `AlgebraicGeometry.isAmple_iff_tensorPower_isAmple`, `AlgebraicGeometry.isAmple_of_exists_section_nonvanishingOpen_eq`, `AlgebraicGeometry.stacksIsInvertible_of_isInvertible`, `AlgebraicGeometry.tensorPowerIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
