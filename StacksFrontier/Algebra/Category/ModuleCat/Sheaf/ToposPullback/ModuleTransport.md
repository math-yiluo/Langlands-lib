# Transporting a module structure along a finite-product-preserving functor

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.ModuleTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site `(C, J)` and a sheaf of `R`-modules `G`, the file writes the abelian-group operations and the scalar multiplication of `G` as morphisms of sheaves of sets, and transports them along any functor `P : Sh(C, J) ⥤ Type t` that preserves finite products. This makes `P` of the underlying sheaf of `G` a module over `P` of the underlying sheaf of `R`, the latter carrying the ring structure `ringObjRing` transported in the companion file on rings. It is the algebraic step the library uses to define inverse images of sheaves of modules along morphisms of topoi.

## Main definitions

- `CategoryTheory.Sheaf.moduleSheafFunctor R` and `moduleSheaf R G`: the underlying sheaf of sets of a sheaf of modules.
- `moduleAddHom`, `moduleNegHom`, `moduleZeroHom`, `moduleSMulHom`: addition, negation, zero section and scalar multiplication as morphisms of sheaves of sets: addition and scalar multiplication out of binary products, the zero section out of the terminal sheaf, negation as an endomorphism.
- Instances `moduleSectionsAddCommGroup` and `moduleSectionsModule` on the sections over an object.
- `moduleAddObj`, `moduleNegObj`, `moduleZeroObj`, `moduleSMulObj`: the transported operations on `P.obj (moduleSheaf R G)`, obtained by applying `P`, with the element calculus `prodObjMk` for the two binary operations.
- `moduleObjAddCommGroup R G P` and `moduleObjModule R G P`: the resulting abelian group and module structures.
- `moduleObjHom R G θ`: for a natural transformation `θ : P ⟶ Q` between such functors, the induced additive map.

## Main results

- The axioms at the level of sheaves of sets: `moduleAddHom_assoc`, `moduleAddHom_zero_add`, `moduleAddHom_neg_add_cancel`, `moduleAddHom_comm`, `moduleSMulHom_one_smul`, `moduleSMulHom_mul_smul`, `moduleSMulHom_smul_add`, `moduleSMulHom_add_smul`; and their transported forms, from `moduleAddObj_assoc` to `moduleSMulObj_add_smul`.
- Computation rules such as `sectionsFunctor_map_moduleAddHom`: the value of each operation on sections.
- Naturality: `moduleAddObj_naturality`, `moduleZeroObj_naturality`, `moduleSMulObj_naturality` for `θ : P ⟶ Q`; and compatibility of a morphism `φ : G ⟶ G'` with the operations, before and after applying `P` (`moduleSheafFunctor_map_add`, `map_moduleSheafFunctor_map_smulObj` and their companions).

## Proof

Each axiom is first proved as an equality of morphisms of sheaves of sets, by checking it on sections, where it is the corresponding axiom of the module `G(X)`; applying `P` to that equality gives the transported axiom. The structures are then assembled with Mathlib's `AddGroup.ofLeftAxioms` and `Module.ofMinimalAxioms`.

## Watch for

- `R` is a sheaf of not necessarily commutative rings. The rings, the modules and the sheaves of sets share one universe `w`, and `HasSheafCompose` is assumed for the forgetful functors of `RingCat` and `AddCommGrpCat`.
- `moduleObjAddCommGroup` and `moduleObjModule` are definitions, not global instances; they have to be supplied locally where used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/ModuleTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
