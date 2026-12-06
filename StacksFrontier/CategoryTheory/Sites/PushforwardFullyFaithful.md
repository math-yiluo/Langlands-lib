# Fully faithful restriction from a fully faithful left adjoint

Module `StacksFrontier.CategoryTheory.Sites.PushforwardFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If v:D→C is a fully faithful left adjoint to u:C→D, restriction along u on presheaves with values in any category A is fully faithful (`fullyFaithfulRestrictionOfAdjoint`). Restriction along v is its left adjoint, and the invertible unit of v ⊣ u identifies the composite with the identity on presheaves on D (`restrictionCompIsoIdOfAdjoint`). For a continuous u this descends to the direct image on sheaves (`fullyFaithfulSheafPushforwardContinuousOfAdjoint`), since the inclusions into presheaves are fully faithful; v need not be continuous. The counit of any supplied adjunction with that sheaf restriction as right adjoint is therefore invertible (`isIso_counit_of_fullyFaithful_leftAdjoint`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/PushforwardFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
