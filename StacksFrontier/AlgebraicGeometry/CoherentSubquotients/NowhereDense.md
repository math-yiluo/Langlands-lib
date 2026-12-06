# Stalks preserve monomorphisms of scheme modules

Module `StacksFrontier.AlgebraicGeometry.CoherentSubquotients.NowhereDense`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a monomorphism f of modules on a scheme X, `mono_stalkFunctor_map` asserts that the induced map of stalks at each point x, as modules over the local ring of X at x (`AlgebraicGeometry.SheafOfModules.stalkFunctor`), is a monomorphism. Forgetting to sheaves of abelian groups preserves monomorphisms by left exactness, and a monomorphism of those sheaves is injective on stalks. This is also injectivity of the induced linear map of stalk modules. The module docstring announces Tag 02OL, the greatest coherent subsheaf with nowhere dense support and the properties of the quotient by it; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentSubquotients/NowhereDense.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 5 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
