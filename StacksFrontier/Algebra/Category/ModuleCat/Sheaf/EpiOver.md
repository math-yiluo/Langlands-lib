# Restriction to a slice site preserves epimorphisms of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiOver`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)`. Assume sheafification for abelian groups in the module universe and that the weak equivalences for this sheafification are the locally bijective maps. Then `Stacks.SheafOfModules.EpiMono.epi_over` states that for any epimorphism `p : M ⟶ N` of sheaves of `R`-modules and any object `T` of `C`, the restricted map `p.over T` is an epimorphism over the slice site.

The proof turns the original epimorphism into local surjectivity, restricts it along `Over.forget T`, and uses the forgetful functor to abelian sheaves to recover an epimorphism. No sectionwise surjectivity is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EpiOver.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
