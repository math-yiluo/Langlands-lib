# One K-flat resolution that remains K-flat on every slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.RestrictionToSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The site is small, with all universes equal, and has weak sheafification of abelian sheaves and locally bijective weak equivalences, also on the slices used. For restriction to a slice site, flatness of an individual module (`isFlat_restriction`) and a strict upper bound on a complex (`isStrictlyLE_restriction`) are preserved. Thus the restriction of a bounded-above complex of flat terms is K-flat (`kFlat_restriction_of_isStrictlyLE`). Restriction is the pushforward along the continuous and cocontinuous forgetful functor of the slice, so it preserves sequential colimits with no binary products on the site (`preservesColimitsOfShape_restriction_of_cocontinuous`); hence the restriction of a sequential colimit of bounded-above complexes of flat modules is K-flat (`kFlat_restriction_of_isColimit_of_cocontinuous`).

The final theorem `exists_kFlatResolution_restriction_forall` chooses one termwise epimorphic quasi-isomorphism from a K-flat complex with flat terms whose restriction is K-flat for every slice at once; it assumes the sheafification hypotheses and the sheaf condition for the forgetful functor from commutative rings to rings on every slice. The argument uses the particular colimit presentation of the resolution, not preservation of K-flatness for arbitrary K-flat complexes. The module docstring also announces the variants that use binary products on the site, including a resolution for one fixed slice, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/RestrictionToSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction`, `Stacks.SheafOfModules.KFlatRestriction.kFlat_restriction_of_isColimit`, `Stacks.SheafOfModules.KFlatRestriction.preservesColimitsOfShape_restriction`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
