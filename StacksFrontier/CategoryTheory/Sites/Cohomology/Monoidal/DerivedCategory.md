# Symmetric monoidal structure on the derived category of modules

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings on a small site, all universes being one universe u, with abelian sheafification and the locally bijective characterization of its inverted maps, `exists_kFlat_resolution` gives every cochain complex of modules a quasi-isomorphism from a K-flat complex for the sheaf tensor.

`derivedMonoidal` puts the derived tensor monoidal structure on the chosen derived category of modules using these resolutions. `derivedSymmetric` gives symmetry for that monoidal structure by descent from the Koszul symmetry of cochain complexes. The structures use the specified derived-category model. The module docstring also announces a bundled structure recording comparison isomorphisms for the tensor product and the unit, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 12 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
