# Checking properties of a relative Proj over affine base opens

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.LocalAtBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For glued relative Proj data, `chartIso` identifies the chart over an affine base open with the inverse image of that open. Both are pullbacks of the structure morphism along the open immersion of U, and `chartArrowIso` identifies the chart structure map with the restriction of the global structure morphism, so a property stable under isomorphism holds for one exactly when it holds for the other (`prop_morphismRestrict_iff`). Thus `prop_toBase_iff` tests any morphism property Zariski-local on the target on all affine chart maps; `prop_toBase` is its sufficient direction.

If the maps from affine base functions to the degree-zero chart rings are isomorphisms, the test reduces further to absolute Proj structure maps to the spectra of the degree-zero rings (`prop_chartToOpen_iff`, `prop_toBase_of_toSpecZero`). `isProper_toBase` proves properness under this degree-zero hypothesis and finite type of each graded section ring over its degree-zero ring. The module docstring also announces separate statements on finite type, separatedness, universal closedness and flatness of the structure morphism, and a transfer through a degree-zero map that is not invertible; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/LocalAtBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Data.flat_toBase`, `Stacks.RelativeProj.Data.locallyOfFiniteType_chartToOpen`, `Stacks.RelativeProj.Data.locallyOfFiniteType_toBase`, `Stacks.RelativeProj.Data.prop_toBase_of_comp`, `Stacks.RelativeProj.Data.universallyClosed_toBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
