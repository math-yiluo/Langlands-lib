# Nonnegative relative dimension over a field

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesSeparablePointsBertini`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, a morphism `p : X ⟶ (fieldChowSituation k).S` to the base (the spectrum of k) of `fieldChowSituation k`, and any point `x ∈ X`, `Stacks.Chow.BertiniChain.relativeDimension_nonneg_of_field` proves that the relative dimension at x is nonnegative. The dimension function of the field base has value zero, so the relative dimension is the nonnegative integer obtained from the transcendence degree by `Cardinal.toNat`. No finite-type, smoothness, or projectivity hypothesis on p is used. The module docstring also announces Stacks 0FH5, that the zero cycles of a smooth projective scheme over k are generated up to rational equivalence by closed points with separable residue field, and the construction of the complementary cycles used for it; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroCyclesSeparablePointsBertini.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Chow.BertiniChain.dimBoundOff_bot`, `Stacks.Chow.BertiniChain.isClosed_and_hasSeparableResidueField_of_smoothOffSupport`, `Stacks.Chow.integralComplementaryCycles`, `Stacks.Chow.mem_closure_separablePointClasses_of_isProjectiveMorphism`, `Stacks.Chow.separablePointComplementaryCycles`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
