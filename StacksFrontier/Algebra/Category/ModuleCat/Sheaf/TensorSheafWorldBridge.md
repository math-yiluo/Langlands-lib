# Tensor coherence on images of pure tensors

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O♯ be a sheaf of commutative rings on a site. Assume the forgetful functor to rings preserves the sheaf condition and the site has weak sheafification of abelian groups with locally bijective weak equivalences. `Stacks.TensorSheafWorld.monoidalCategory` is the monoidal structure of Tag 01CA on sheaves of modules over `toRingCat J O♯`, taken from `Stacks.SheafOfModules.Strict.monoidalCategory` with the sheaf condition that `toRingCat J O♯` carries. Write η for the map from the sectionwise tensor presheaf to its sheafification. Then `tensorSheafBifunctor_map_val_app_tensorSheafUnit` sends η(x ⊗ y) to η(f(x) ⊗ g(y)) under the tensor product of `Stacks.SheafOfModules.Tensor.sheafTensor`. The lemmas `associator_hom_val_app_tensorSheafUnit`, `leftUnitor_hom_val_app_tensorSheafUnit` and `rightUnitor_hom_val_app_tensorSheafUnit` compute reassociation and scalar multiplication on these images. The whiskering lemmas apply a map in just one factor, by naturality of the sheafification unit. These five lemmas take the hypothesis `hO` that the ring presheaf `structureRingPresheaf O♯.obj` is a sheaf, and in all of them rings and modules lie in one universe.

The theorem `tensorObj_hom_ext₂` checks equality of presheaf maps on triples of pure tensors. If the first tensor is mapped into another presheaf by a locally surjective map, `tensorObj_hom_ext_of_isLocallySurjective` still gives equality for maps to a separated target: the equalities can be checked after local lifts. The sheaf version `tensorSheaf_hom_ext₂` uses this for the inner tensor and the sheafification adjunction for the outer one. Images of triple pure tensors need not exhaust the sections over a fixed object. The module docstring also announces `rfl` lemmas identifying the two spellings of the tensor product and the multiplication of a sheaf of graded algebras with its associativity; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafWorldBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 11 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
