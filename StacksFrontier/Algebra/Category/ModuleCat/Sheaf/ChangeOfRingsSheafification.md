# Extension of scalars for sheaves of modules by sheafification

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : O₁ ⟶ O₂` of sheaves of commutative rings on a site `(C,J)`, `Stacks.Sheaves.ChangeOfRings.changeOfRings` extends a sheaf of `O₁`-modules to one of `O₂`-modules. It forgets to a module presheaf, applies extension of scalars on each object, and sheafifies the resulting `O₂`-module presheaf.

The object and ring universes are `u`, the morphism universe of `C` is independent, and the module universe is `max u v`. The construction assumes that forgetting commutativity preserves the sheaf condition for the given topology, and weak sheafification of abelian groups in the module universe with weak equivalences the locally bijective maps. The second module docstring describes the adjunction with restriction of scalars, `Stacks.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction`, and says that this file attaches Tag 03CZ to it; that adjunction is defined in another file, and this file contains no declaration or command concerning it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03CZ](https://stacks.math.columbia.edu/tag/03CZ) | `Stacks.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
