# Extending an affine section into a finite-type quasi-coherent submodule

Module `StacksFrontier.AlgebraicGeometry.ColimitClose.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine scheme a global section of a quasi-coherent module lies in the span of its singleton (`mem_spanRestrictFamily_top`), hence in the subsheaf defined by those affine spans (`mem_obj_spanRestrictSubsheaf_top`).

For X quasi-compact and quasi-separated and F quasi-coherent, `affineSections_of_qcqs` proves `Tag01PGColimit.AffineSections F`: every section of F over an affine open U is in the image of a finite-type quasi-coherent subobject of F. Regard the section as global on U and form its finite-type span subsheaf. Tag 01PF, as `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs`, supplies a finite-type quasi-coherent submodule on X restricting to that subsheaf. Section membership is local, and the concrete submodule inclusion identifies its sectionwise image with the image of the corresponding categorical subobject. The statement gives the affine-section lifting property, not an isomorphism of colimits: the colimit statement of Tag 01PG that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ColimitClose/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01PGColimitClose.isColimit_finiteTypeQuasicoherentSubobjectCocone`, `Stacks.AlgebraicGeometry.Tag01PGColimitClose.nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
