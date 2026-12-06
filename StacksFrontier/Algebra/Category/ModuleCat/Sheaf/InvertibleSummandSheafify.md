# Locally bijective tensor pairings and their restrictions to slices

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleSummandSheafify`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.SheafOfModules`, `isLocallyInjective_of_universal` applies to a map `K ⟶ A.val` into a module sheaf such that all maps from `K` into module sheaves factor uniquely through it. The sheafification unit factors through this map and is locally injective, so the map itself is locally injective. This uses weak abelian-group sheafification and locally bijective weak equivalences on the base site.

Under these hypotheses, `exists_locallyBijective_pairing` associates to an invertible module sheaf `L` over a sheaf of commutative rings `O` a presheaf-level pairing `L.val ⊗ N_p ⟶ O` which is locally surjective and locally injective. It takes the preimage of the structure sheaf under the tensor equivalence and composes the universal map from the presheaf tensor with the isomorphism from the sheaf tensor to the structure sheaf. The two local conditions follow from universality.

The construction `slicePairing` restricts a presheaf pairing to the slice over an object `V`, using the monoidal comparison maps for restriction; local injectivity and surjectivity are preserved because the slice projection is cocontinuous. The construction `sliceSection` views a section over `V` as a global section on the slice. Separately, `exists_fin_tmul_eq` expresses an element of a tensor product of modules over a commutative ring as a finite sum of pure tensors, using the span by pure tensors and absorbing coefficients into their first factors.

The module docstring says that the file proves Tag 0B8N (b) and lists a single-object splitting from a dual basis; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleSummandSheafify.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_isSplitMono_over`, `Stacks.SheafOfModules.slicePairing_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
