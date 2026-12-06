# Flat modules under extension of scalars for a ringed topos

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.ChangeOfRingsReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Extension of scalars along a map of sheaves of commutative rings preserves flatness (Tag 05V4): this is `isFlat_extendScalars`, using `extendScalarsIsoChangeOfRings`, which identifies the left adjoint of restriction of scalars with the sheafified sectionwise tensor product. The file applies this result to the change-of-rings factor `h^*` of the factorization `f^* ≅ g^* ⋙ h^*` of pullback along `f : RingedToposSiteHom X Y` (`isFlat_pullbackTopos_auxHomH`). Consequently, by `isFlat_pullbackTopos_of_isFlat_pullbackTopos_auxHomG`, if the other factor `g^*`, whose underlying functor is that of `f`, sends a given module to a flat one, then the full pullback does as well. No morphism-of-sites hypothesis is used, and all universes are equal. This is the change-of-rings contribution to preservation of flatness (Tag 05VD), not a proof for the remaining factor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/ChangeOfRingsReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.DerivedPullback.FlatExtendScalars.pullbackPreservesIsFlat_of_auxHomG`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
