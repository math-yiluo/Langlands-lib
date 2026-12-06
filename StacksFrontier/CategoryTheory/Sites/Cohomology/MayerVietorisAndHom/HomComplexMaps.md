# Bifunctorial maps of internal Hom complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.MayerVietorisAndHom.HomComplexMaps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with `HasWeakSheafify X.J AddCommGrpCat`, and consider the internal Hom complexes `sheafHomComplex X K L` of complexes of modules. The condition `IsInducedSheafHomComplexMap` characterizes an induced map of internal Hom complexes by its values on local cochains on all slices: precompose in the source and postcompose in the target. These prescriptions first define degree maps (`precompDegreeMap`, `postcompDegreeMap`) and respect differentials and restrictions, giving `precompComplexMap`, `postcompComplexMap` and their composite `canonicalSheafHomComplexMap`. Maps satisfying the local formula are unique (`induced_map_ext`) and compose compatibly (`induced_map_comp`), which gives the canonical action `sheafHomComplexConstruction`, with induced maps `sheafHomComplexMap`.

For a short complex `S` of complexes that is split in each degree and a complex `K`, `internalHomComplex_termwiseSplit_first` shows that the maps induced by `S.g` and `S.f` into `K` compose to zero and form a short complex split in each degree; the splittings are obtained by precomposing with those of `S`. The module docstring also announces the corresponding statement in the covariant variable, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/MayerVietorisAndHom/HomComplexMaps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 47 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.InternalHom.internalHomComplex_termwiseSplit_second`, `Stacks.Cohomology.InternalHom.sectionCochain_induced_postcomp`, `Stacks.Cohomology.InternalHom.termwiseSplit_second_aux`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
