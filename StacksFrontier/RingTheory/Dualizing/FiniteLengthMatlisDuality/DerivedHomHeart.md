# Derived Hom of finite-length modules into a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.FiniteLengthMatlisDuality.DerivedHomHeart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and modules live in `ModuleCat.{max v u} A`.

- `Dualizing.FiniteLengthModules A`: the full subcategory of modules of finite length.
- `Dualizing.derivedHomFiniteLengthFunctor A K`: the contravariant functor `N ↦ RHom_A(N, K)` on finite-length modules, for a fixed object `K` of the derived category.
- `Dualizing.matlisDualFiniteLengthFunctor A E`: the contravariant functor `N ↦ Hom_A(N, E)` placed in degree zero.
- `Dualizing.finiteCohomology_single`: a finite module placed in degree zero has finitely generated cohomology in every degree.
- `Dualizing.supportDim_le_of_support_subset`: support dimension is monotone in the support.

The rest of the file is private. For a normalized dualizing complex `K` over a Noetherian local ring, derived Hom of a finite-length module into `K` is concentrated in degree zero (`finiteLength_derivedHom_isHeart`), and its degree-zero cohomology has finite length. The vanishing of `Ext^n(M, K)` for `n ≠ 0` is proved by induction on a composition series: a simple module is the residue field, where normalization gives the vanishing, and the long exact sequence passes it along extensions. Degree-zero cohomology then defines a contravariant functor from finite-length modules to themselves, `derivedHomFiniteLengthHeartFunctor`, which is an equivalence (`derivedHomFiniteLengthHeartFunctor_isEquivalence`): full faithfulness comes from the duality equivalence of `RHom_A(-, K)` on objects with finite cohomology and the full faithfulness of the degree-zero embedding, essential surjectivity from biduality. The file also proves that a finite-length module over a local ring is killed by a power of the maximal ideal and has finite length over the Artinian quotient.

The comparison of `derivedHomFiniteLengthFunctor` with `matlisDualFiniteLengthFunctor` is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 IV 4.2 | `FiniteLengthModules` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/FiniteLengthMatlisDuality/DerivedHomHeart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 36 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.derivedHomFiniteLengthFunctor_eq_restriction`, `Dualizing.derivedHomFiniteLength_obj_iso_singleHomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
