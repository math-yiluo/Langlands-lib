# The internal Hom of module sheaves

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space `X` with a sheaf of commutative rings `Rc` and two sheaves of modules `F` and `G`, the definition `internalSheafHom` packages the internal-Hom presheaf `internalHom` of Tag 03EM as a `SheafHom Rc F G`. The presheaf is a sheaf because `G` is (`internalHom_isSheaf`). Its sections over an open `U` are additively equivalent to morphisms `F.over U ⟶ G.over U`, through the full faithfulness of the forgetful functor to presheaves of modules, and the equivalence is compatible with restriction and with scalar multiplication by definition.

The module docstring announces a theorem extending a map of stalks to a morphism on a neighbourhood (Tag 01Y4); that theorem is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/LocalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.SheafHomStalk.exists_localHom_of_stalkLinearMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
