# Coherence maps for the tensor product of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings on a site (C, J) whose underlying presheaf of rings is a sheaf (hypothesis `hO`), and assume that weak sheafification of abelian groups exists and that its weak equivalences are the locally bijective maps; rings and modules share the universe `w`. The tensor product of two sheaves of modules is the sheafification of the objectwise tensor product of the underlying presheaves, and its constraints are built the same way.

## Main definitions and results

- `Stacks.SheafOfModules.tensorSheafLeftUnitor`: the left unit constraint O ⊗ M ≅ M, the sheafified presheaf left unitor followed by `sheafifyValIso`, the counit isomorphism from the sheafification of a sheaf to the sheaf.
- `tensorSheafAssocLeft` and `tensorSheafAssocRight` identify the sheafification of the presheaf (M ⊗ N) ⊗ P, resp. M ⊗ (N ⊗ P), with the nested tensor product of sheaves, through the sheafification unit on the inner factor. `tensorSheafAssociator`: the associativity constraint (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P), the sheafified presheaf associator read between these two isomorphisms.
- For the monoidal structure `monoidalCategory` obtained by localizing presheaves of modules along sheafification, `localized_leftUnitor_hom`, `localized_rightUnitor_hom`, `localized_associator_hom` and `localized_braiding_hom` express its constraints at sheafified presheaves through `sheafifyTensorIso`, whose naturality is `sheafifyTensorIso_hom_natural_left`, `sheafifyTensorIso_inv_natural_left`, `sheafifyTensorIso_hom_natural_right` and `sheafifyTensorIso_hom_natural`. With `tensorObjIso_hom_eq`, `tensorObjIso_inv_eq` and `sheafify_map_toSheafify_eq` (sheafification sends the unit at a presheaf to an inverse of the counit), `assoc_key`, proved in the two steps `assoc_step_left` and `assoc_step_mid`, says that the sheafified presheaf associator is the localized associator conjugated by `tensorObjIso`. Likewise `leftUnitor_hom_eq`, `rightUnitor_hom_eq` and `braiding_hom_eq` express the localized left unitor, right unitor and braiding through `tensorObjIso` and `tensorSheafLeftUnitor`, `tensorLeftFunctorObjUnitIso` and `tensorSheafBraiding`.
- `Strict_associator_eq`, `Strict_leftUnitor_eq`, `Strict_rightUnitor_eq` and `Strict_braiding_eq`: the associator, unitors and braiding of the strict structure `Strict.monoidalCategoryStruct` are `tensorSheafAssociator`, `tensorSheafLeftUnitor`, `tensorLeftFunctorObjUnitIso` and `tensorSheafBraiding`. `Strict_tensorHom_eq`: its tensor product of morphisms f and g is the sheafification of f.val ⊗ g.val, proved with the naturality of the counit, `sheafifyValIso_hom_naturality`.
- With `Strict.monoidalCategory` and `Strict.braidedCategory` as local instances, the same statements read `associator_eq_tensorSheafAssociator`, `leftUnitor_eq_tensorSheafLeftUnitor`, `rightUnitor_eq_tensorSheafRightUnitor`, `braiding_eq_tensorSheafBraiding` and `tensorHom_eq_sheafify_map`. `whiskerLeft_eq_sheafify_map` and `whiskerRight_eq_sheafify_map` are the cases with an identity morphism, and `tensorSheafMapIso_hom_eq` says that `TensorPower.tensorSheafMapIso O hO i j` has forward map i.hom ⊗ j.hom.

## Watch for

- The right side of `rightUnitor_eq_tensorSheafRightUnitor` is `tensorLeftFunctorObjUnitIso`; nothing named `tensorSheafRightUnitor` is declared.
- `comp_assoc₃` reassociates a four-fold composite in an arbitrary category; it serves where `rw` and `simp` fail on composites whose objects agree only by unfolding the structure sheaf.
- The module docstring also announces the pentagon, triangle and hexagon identities, further unit coherences and a result on multiplication by the zeroth tensor power; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 36 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
