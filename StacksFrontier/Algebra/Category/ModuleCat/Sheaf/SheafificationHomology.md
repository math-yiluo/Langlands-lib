# Sheafification of homology of the underlying presheaf complex

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a small site with sheafification of abelian groups, inverting precisely the locally bijective maps; the site, the rings and the modules are in one universe. For any integer q, `Stacks.Cohomology.sheafificationHomologyIso` identifies, naturally on the homotopy category of complexes of sheaves of R-modules, the sheafification of degree-q homology of the underlying complex of module presheaves with the degree-q homology of the original module-sheaf complex.

On the presheaf side the homology is read after passage from the homotopy category to a chosen derived category; the factorization of homology through that passage allows it to be computed in the homotopy category instead. Exact sheafification commutes with homology there, and the adjunction counit identifies sheafification of the underlying presheaf of a sheaf with the sheaf itself. No particular model of the presheaf derived category is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
