# Finite generation on affine schemes

Module `StacksFrontier.AlgebraicGeometry.CoherentTFAE.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules `M` over a sheaf of rings on a site, `Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_generatingSections` shows that finitely many generating global sections imply `M.IsFiniteType`. The generating family gives local generators by restriction on the trivial cover. The theorem assumes binary products in the site, weak sheafification of abelian groups on the site, sheafification on every slice, and the locally bijective description of weak equivalences for each.

Let `R` be a commutative ring and `M` an `R`-module. A family of elements indexed by `ι` gives a map from the free sheaf on `ι` to `M^~` (`tildeFreeHom`), by applying tilde to the linear combination map and identifying the associated sheaf of the free module with the free sheaf. If the family spans `M`, the linear combination map is surjective and tilde preserves its epimorphism, so `epi_tildeFreeHom` proves the sheaf map epic. `tildeGeneratingSections` packages it as generating sections of `M^~`.

Conversely, `finite_of_epi_free_tilde` assumes an explicit epimorphism from a free sheaf on a finite index type onto `M^~`. Using fullness of tilde and the free-sheaf identification, it comes from a map from a finite free `R`-module onto `M`: `epi_of_map_epi` reflects epicness by faithfulness, and epic module maps are surjective.

The module docstring also announces that `M^~` is of finite type when `M` is finite, and the case of finitely many global generating sections of `M^~`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentTFAE/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentTFAE.finite_of_generatingSections_tilde`, `Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_tilde`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
