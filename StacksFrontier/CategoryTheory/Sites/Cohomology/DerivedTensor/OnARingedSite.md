# K-flatness and the derived tensor specification on a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.OnARingedSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with sections in `max u v w`, `SheafMod` is the category of sheaves of modules and the abbreviation `KFlat` expresses that total tensor with the given complex in the second slot sends every acyclic cochain complex in the first slot to an acyclic complex. In the small-site setting with all universes equal, with `Modules` the sheaves of modules and `DerivedModules` their unbounded derived category, `DerivedTensorProduct` specifies the bifunctor on the unbounded derived category, the K-flat comparisons, a map to ordinary total tensor, and separate triangulated exactness with coherent shifts. The abbreviation `commShift_left` reads the shift data for the functor with right factor fixed.

The theorem `exists_kFlat_quasiIso` proves that every complex of module sheaves in that setting receives a quasi-isomorphism from a K-flat complex, by the K-flat resolution theorem. Unlike the definition of the derived tensor datum, this statement does not require a derived category to have been chosen. The K-flatness hypotheses of `DerivedTensorProduct` are `Stacks.SheafOfModules.KFlat`, and `exists_kFlat_quasiIso` states K-flatness as `CochainComplex.KFlatBifunctor.KFlat`; neither is phrased through the file's `KFlat`. The module docstring also announces the one-variable derived tensor product with a K-flat complex, the characterization of the comparisons through K-flat resolutions and the localization of the K-flat complexes onto the derived category; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/OnARingedSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 25 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
