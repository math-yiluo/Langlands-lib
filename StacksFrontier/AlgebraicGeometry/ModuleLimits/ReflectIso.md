# Invertibility after iterated and composite pullback

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.ReflectIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `q : W ⟶ Z`, `g : Z ⟶ X` and `pi : W ⟶ X` be morphisms of schemes with `hpi : q ≫ g = pi`. For a map `χ : F ⟶ F'` of modules on X, `Stacks.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff` equates invertibility after pulling back along `pi` with invertibility after successive pullbacks along g and q. Naturality of the canonical comparison `canHom` makes the two maps conjugate by isomorphisms. No inverse system is assumed.

The module docstring announces the reflection of isomorphisms through a cofiltered limit of schemes; the file does not hold it, and the variables `D` and `c` of its section `Limit` are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/ReflectIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_isIso_pullback_map_of_isLimit`, `Stacks.AlgebraicGeometry.ModuleLimits.pullback_map_comp_eq_id_of_comp_canHom_eq`, `Stacks.AlgebraicGeometry.ModuleLimits.pullback_map_comp_eq_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
