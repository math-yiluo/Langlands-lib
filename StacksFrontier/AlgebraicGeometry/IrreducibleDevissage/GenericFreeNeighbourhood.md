# Finite free neighbourhoods of a generic point

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.GenericFreeNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Z be an integral scheme with generic point ξ. `isField_stalk_of_isGenericPoint` shows that the local ring of Z at ξ is a field, being the function field of Z. For a module G of finite type, `exists_nonempty_stalk_linearEquiv_finsupp_of_isGenericPoint` makes the stalk of G at ξ a finite-dimensional vector space: it gives a linear equivalence with `ULift (Fin r) →₀ K` over the `RingCat`-valued stalk K of the structure sheaf. Two algebraic lemmas serve here. `module_finite_of_ringEquiv` transports finiteness of a module along a ring equivalence that matches the scalar actions, which bridges the stalks taken in `CommRingCat` and in `RingCat`, and `nonempty_linearEquiv_finsupp_of_isField` gives a finite module over a ring that is a field a basis indexed by `ULift (Fin r)`.

For G of finite presentation, `exists_nonempty_over_iso_free_near_genericPoint_of_isFinitePresentation` spreads that basis out by Tag 0B8J: on some open U containing ξ, `G.over U` is isomorphic to the free module on `ULift (Fin r)`. `freeOverEquivIso` identifies the free module on the open subscheme U with the image under `overEquiv U` of the free module over the sliced structure sheaf, and `restrictFunctorIsoOfOverIso` and `overIsoOfRestrictIso` pass between trivializations of `G.over U` and of the restriction of G along `U.ι`. Hence `exists_isIso_restrictFunctor_free_near_genericPoint_of_isFinitePresentation`, the trivialization after restriction along `U.ι`, and `exists_isIso_restrictFunctor_free_near_genericPoint`, its version for a coherent module on an integral, locally Noetherian scheme.

`freeCoproductIsoAux` identifies the coproduct of r copies of the structure sheaf with the free module on `ULift (Fin r)` over any sheaf of rings, with a local instance giving presheaves of modules colimits of discrete shape; `freeCoproductIso` is the case of a scheme. With the coherence of the structure sheaf (Tag 01XZ) and of finite biproducts of copies of a coherent module, `isCoherent_free_ulift` shows that this free module is coherent on a locally Noetherian scheme.

The computation of `freeCoproductIso` on each inclusion, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 8.2.1 | `isField_stalk_of_isGenericPoint` | partial |
| EGA | IV 8.1.2 | `isField_stalk_of_isGenericPoint` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericFreeNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 14 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IrreducibleDevissage.exists_nonempty_over_iso_free_near_genericPoint`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.freeCoproductIsoAux_hom_ι`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.freeCoproductIso_hom_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
