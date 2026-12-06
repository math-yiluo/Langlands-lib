# Bases for sections of a finite free sheaf and its symmetric powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a site, with underlying ring presheaf a sheaf, and let `I` be a finite index type with decidable equality. For an object `V`, `Stacks.SheafOfModules.freeCoordLinearEquiv` identifies sections of the free module sheaf on `I` over `V` with `I`-tuples of elements of `O(V)`. The map is given by the coordinate projections, which are linear and jointly give a bijection because a finite free sheaf is a finite biproduct. `freeCoordBasis` transports the coordinate basis through the inverse equivalence.

For `n ≥ 0`, `basisSymPowSections` gives a basis of sections of the presheaf symmetric power of the underlying free module presheaf, indexed by finitely supported functions `d : I → ℕ` with total degree `n`. It transports the usual monomial basis through the sectionwise symmetric-power equivalence.

The ring, section and index universes coincide. Weak sheafification of abelian groups and the locally bijective description of its weak equivalences are assumed. The symmetric-power basis is a statement on sections, not an isomorphism of sheaves. The module docstring also announces an exterior-power basis and the freeness and finiteness of the sectionwise powers; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.basisExtPowSections`, `Stacks.SheafOfModules.finite_extPowSections`, `Stacks.SheafOfModules.finite_freeSections`, `Stacks.SheafOfModules.finite_symPowSections`, `Stacks.SheafOfModules.free_extPowSections`, `Stacks.SheafOfModules.free_freeSections`, `Stacks.SheafOfModules.free_symPowSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
