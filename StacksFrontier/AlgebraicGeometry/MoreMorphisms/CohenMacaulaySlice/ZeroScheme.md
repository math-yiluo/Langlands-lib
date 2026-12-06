# The zero scheme of a regular sequence of germs

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.ZeroScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A point where the germs of a list of global functions are regular belongs to the closed subscheme cut out by the list: the generated ideal in the local ring is proper, so each germ lies in the maximal ideal (`Stacks.AlgebraicGeometry.mem_maximalIdeal_of_mem_of_isRegular`, `mem_support_ofIdealTop_of_isRegular_germ`). On an affine scheme the ideal is the kernel of the zero scheme's map on global sections, and its germ ideal is the corresponding kernel on local rings (`ker_appTop_subschemeι_ofIdealTop`, `ker_stalkMap_subschemeι_ofIdealTop`). There, a finitely generated ideal gives a locally finitely presented closed immersion (`locallyOfFinitePresentation_subschemeι_ofIdealTop`).

Since the stalk map of the closed immersion is the quotient by that germ ideal, for `X` affine, flatness of the quotient local ring over the base stalk gives flatness of the zero scheme over the base at that point (`flat_stalkMap_subschemeι_comp_of_flat_quotient`, via the ring lemma `flat_comp_of_flat_quotient`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/ZeroScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
