# The ringed topos presented by a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Modules.LocalizationRingedSites.Morphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ringedTopos X` reads a ringed site `X : RingedSite.{u, v, max u v w}` as a ringed topos `RingedTopos.{v, u, max u v w}` with the same underlying category, topology and commutative structure sheaf. `ringSheaf_ringedTopos` states, by `rfl`, that forgetting commutativity of its structure sheaf gives the same sheaf of rings as for `X`.

The module docstring announces the localization morphism of ringed topoi `(Sh(C/U), O|_U) ⟶ (Sh(C), O)` (Tag 04IX); it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/LocalizationRingedSites/Morphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.localizationMorphism`, `AlgebraicGeometry.RingedSite.localizationMorphism_fSharp`, `AlgebraicGeometry.RingedSite.localizationMorphism_fSharpInverseImage`, `AlgebraicGeometry.RingedSite.localizationMorphism_toToposHom`, `AlgebraicGeometry.RingedSite.ringSheafMap_overFsharpAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
