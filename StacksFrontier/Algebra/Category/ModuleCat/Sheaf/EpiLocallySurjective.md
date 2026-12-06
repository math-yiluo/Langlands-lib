# Epimorphisms of sheaves of modules are locally surjective

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)`. For a morphism `f : M ⟶ N` of sheaves of `R`-modules, `isLocallySurjective_of_epi` shows that an epimorphism induces a locally surjective map of presheaves of abelian groups. It assumes abelian-group sheafification in the module universe and that the weak equivalences there are the locally bijective maps. The module and ring universes need not coincide.

The proof factors `f` through its presheaf image: the map onto the image is sectionwise surjective, and sheafifying the image inclusion yields an isomorphism. Here `counitApp` is the isomorphism from sheafifying a sheaf's underlying presheaf back to the sheaf.

Conversely, `epi_of_isLocallySurjective` uses faithfulness of the forgetful functor and needs neither sheafification assumption. Under those assumptions, `preservesEpimorphismsToSheaf` gives preservation of epimorphisms by that functor. For an epimorphism, `imageSieve_mem_of_epi` and `exists_covering_of_epi` give a covering sieve along which each target section lifts; the section need not lift globally. The module docstring also lists `epi_iff_isLocallySurjective` and `epi_toSheaf_map`; they are not in this file.

Stacks Project, Tag 01AH.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EpiLocallySurjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.EpiMono.epi_iff_isLocallySurjective`, `Stacks.SheafOfModules.EpiMono.epi_toSheaf_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
