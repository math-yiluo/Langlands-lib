# Inverse image of sheaves of rings and modules along a morphism of topoi

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.InverseImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Sh(C) → Sh(D)` be a morphism of topoi and `O` a sheaf of rings on `D`. The inverse image `f⁻¹` on sheaves of sets is left exact, hence preserves finite products; transporting the ring and module operations along it makes `f⁻¹O` a sheaf of rings and `f⁻¹G`, for each sheaf of `O`-modules `G`, a sheaf of `f⁻¹O`-modules, functorially in `G`. The definitions use any finite-product-preserving functor `Φ : Sh(D, K) ⥤ Sh(C, J)` of sheaves of sets.

## Main definitions

- `Stacks.Sheaves.ToposPullback.pullbackRingPresheaf` and `pullbackRingSheaf J Φ O`: the inverse-image sheaf of rings, whose sections over `X` are those of `Φ` applied to the underlying sheaf of sets of `O`, with the transported ring structure.
- `pullbackModuleAb`, `pullbackModuleVal`, `pullbackModuleObj`, `pullbackModuleMap` and `pullbackModuleFunctor`: the same for sheaves of modules, as a functor from sheaves of `O`-modules to sheaves of modules over `pullbackRingSheaf J Φ O`.

## Main results

- `ringAdd_map_aux'`, `ringMul_map_aux'`, `moduleAdd_map_aux'` and `moduleSMul_map_aux'`: `Φ` of each binary operation of `O` or `G` is the product comparison of `Φ` followed by the corresponding operation of the inverse image; `ringZero_map_aux`, `ringOne_map_aux` and `moduleZero_map_aux` do the same for zero and one with the terminal comparison. Negation is not treated.
- `pullbackModuleMap_val_app_apply`: on sections, the inverse image of a module morphism is `Φ` of its underlying map of sheaves of sets.

Ring and module axioms come from the transported operations on sets; naturality of the operations makes the restriction maps ring homomorphisms and semilinear. The sheaf conditions are those of the underlying sheaves of sets `Φ` produces, lifted along the forgetful functors (`Presheaf.isSheaf_ringCat_of_isSheaf_forget` for rings).

## Watch for

- `O` is a sheaf of not necessarily commutative rings. Sections on each site live in the universe of its topos of sets (`ww`, `ww'`), and `HasSheafCompose` is assumed for the forgetful functors of `RingCat` and `AddCommGrpCat`.
- The module docstring also lists the element calculus (`prodObjMk`, `ringObjRing`, `moduleObjModule`) and `Presheaf.isSheaf_ringCat_of_isSheaf_forget`; these are used here but defined in the imported transport files. It also lists a structure packaging the inverse-image ring and module functor, and the resulting main result for a morphism of topoi; they are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 2.2 | `pullbackRingPresheaf` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 21 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
